// Rubik's Cube solver v3 — WASM core.
// An original implementation of Kociemba's two-phase algorithm, written from
// the public description of the algorithm and the kit's cube convention
// (facelet order U,R,F,D,L,B; move = face*3 + power). No code is copied
// from the house baseline. Ported from our own JS v2 solver (same tables,
// same search), for speed: the phase-1 search tracks coordinates
// (twist, flip, slice) via move tables only, no cubie state in the DFS.
//
// The JS/TS driver owns: facelet parsing, whole-cube rotations (axes),
// NISS (inverse cube), budgets and verification by replay. This module
// only builds the tables once and runs one bounded two-phase search per
// call. All budgets are node counts, never the clock, so runs are
// byte-identical.
#![no_std]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    unsafe { core::arch::wasm32::unreachable() }
}

pub const OPP: [usize; 6] = [3, 4, 5, 0, 1, 2];

// The six basic face turns (U,R,F,D,L,B), as cubie permutations +
// orientation deltas. Convention: new = state * move, i.e.
//   cp[to] = state.cp[m.cp[to]], co[to] = (state.co[m.cp[to]] + m.co[to]) % 3
//   ep[to] = state.ep[m.ep[to]], eo[to] = (state.eo[m.ep[to]] + m.eo[to]) % 2
#[derive(Clone, Copy)]
pub struct CubieMove {
    pub cp: [u8; 8],
    pub co: [u8; 8],
    pub ep: [u8; 12],
    pub eo: [u8; 12],
}

pub const BASIC: [CubieMove; 6] = [
    CubieMove {
        cp: [3, 0, 1, 2, 4, 5, 6, 7],
        co: [0, 0, 0, 0, 0, 0, 0, 0],
        ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
        eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    },
    CubieMove {
        cp: [4, 1, 2, 0, 7, 5, 6, 3],
        co: [2, 0, 0, 1, 1, 0, 0, 2],
        ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
        eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    },
    CubieMove {
        cp: [1, 5, 2, 3, 0, 4, 6, 7],
        co: [1, 2, 0, 0, 2, 1, 0, 0],
        ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
        eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
    },
    CubieMove {
        cp: [0, 1, 2, 3, 5, 6, 7, 4],
        co: [0, 0, 0, 0, 0, 0, 0, 0],
        ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
        eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    },
    CubieMove {
        cp: [0, 2, 6, 3, 4, 1, 5, 7],
        co: [0, 1, 2, 0, 0, 2, 1, 0],
        ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
        eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    },
    CubieMove {
        cp: [0, 1, 3, 7, 4, 5, 2, 6],
        co: [0, 0, 1, 2, 0, 0, 2, 1],
        ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
        eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
    },
];

#[derive(Clone, Copy, Default)]
pub struct Cubie {
    pub cp: [u8; 8],
    pub co: [u8; 8],
    pub ep: [u8; 12],
    pub eo: [u8; 12],
}

pub fn mul_cubie(a: &Cubie, b: &CubieMove) -> Cubie {
    let mut cp = [0u8; 8];
    let mut co = [0u8; 8];
    let mut ep = [0u8; 12];
    let mut eo = [0u8; 12];
    for i in 0..8 {
        cp[i] = a.cp[b.cp[i] as usize];
        co[i] = (a.co[b.cp[i] as usize] + b.co[i]) % 3;
    }
    for i in 0..12 {
        ep[i] = a.ep[b.ep[i] as usize];
        eo[i] = (a.eo[b.ep[i] as usize] + b.eo[i]) % 2;
    }
    Cubie { cp, co, ep, eo }
}

pub const IDENTITY: Cubie = Cubie {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
};

// The 18 moves, built once at startup: move m = face*3 + power.
pub static mut MOVE_CP: [[u8; 8]; 18] = [[0; 8]; 18];
pub static mut MOVE_CO: [[u8; 8]; 18] = [[0; 8]; 18];
pub static mut MOVE_EP: [[u8; 12]; 18] = [[0; 12]; 18];
pub static mut MOVE_EO: [[u8; 12]; 18] = [[0; 12]; 18];

pub fn inv_move(m: usize) -> usize {
    let p = m % 3;
    m - p + if p == 1 { 1 } else if p == 0 { 2 } else { 0 }
}

// ------------------------------------------------------------------ coords
pub const FACT: [usize; 8] = [1, 1, 2, 6, 24, 120, 720, 5040];

pub fn c12(n: i32, k: i32) -> i32 {
    if n < k || k < 0 || n < 0 {
        return 0;
    }
    // small binomial via Pascal (n <= 12)
    let mut c = [[0i32; 13]; 13];
    for nn in 0..=12 {
        c[nn][0] = 1;
        for kk in 1..=nn {
            c[nn][kk] = c[nn - 1][kk - 1] + c[nn - 1][kk];
        }
    }
    c[n as usize][k as usize]
}

pub fn twist_of(co: &[u8; 8]) -> usize {
    let mut t = 0usize;
    for i in 0..7 {
        t = t * 3 + co[i] as usize;
    }
    t
}

pub fn decode_twist(mut t: usize, co: &mut [u8; 8]) {
    let mut s = 0u8;
    for i in (0..7).rev() {
        co[i] = (t % 3) as u8;
        s += co[i];
        t /= 3;
    }
    co[7] = (3 - (s % 3)) % 3;
}

pub fn flip_of(eo: &[u8; 12]) -> usize {
    let mut f = 0usize;
    for i in 0..11 {
        f = f * 2 + eo[i] as usize;
    }
    f
}

pub fn decode_flip(mut f: usize, eo: &mut [u8; 12]) {
    let mut s = 0u8;
    for i in (0..11).rev() {
        eo[i] = (f & 1) as u8;
        s += eo[i];
        f >>= 1;
    }
    eo[11] = s % 2;
}

pub fn slice_of(ep: &[u8; 12]) -> usize {
    let mut pos = [0i32; 4];
    let mut n = 0usize;
    for p in 0..12 {
        if ep[p] >= 8 {
            pos[n] = p as i32;
            n += 1;
        }
    }
    (c12(pos[0], 1) + c12(pos[1], 2) + c12(pos[2], 3) + c12(pos[3], 4)) as usize
}

pub const SOLVED_SLICE: usize = 494;

pub fn decode_slice(idx: usize, pos: &mut [i32; 4]) {
    let mut rem = idx as i32;
    for k in (1..=4).rev() {
        let mut n = (k - 1) as i32;
        while c12(n + 1, k as i32) <= rem {
            n += 1;
        }
        pos[4 - k as usize] = n;
        rem -= c12(n, k as i32);
    }
    pos.sort_unstable();
}

pub fn perm8_of(p: &[u8; 8]) -> usize {
    let mut idx = 0usize;
    for i in 0..7 {
        let mut c = 0usize;
        for j in (i + 1)..8 {
            if p[j] < p[i] {
                c += 1;
            }
        }
        idx += c * FACT[7 - i];
    }
    idx
}

pub fn decode_perm8(mut idx: usize, p: &mut [u8; 8]) {
    let mut avail = [0u8, 1, 2, 3, 4, 5, 6, 7];
    for i in 0..8 {
        let f = FACT[7 - i];
        let d = idx / f;
        idx %= f;
        p[i] = avail[d];
        avail.copy_within(d + 1.., d);
    }
}

pub fn edge_ud_of(ep: &[u8; 12]) -> usize {
    let mut idx = 0usize;
    for i in 0..7 {
        let mut c = 0usize;
        for j in (i + 1)..8 {
            if ep[j] < ep[i] {
                c += 1;
            }
        }
        idx += c * FACT[7 - i];
    }
    idx
}

pub fn edge_slice_of(ep: &[u8; 12]) -> usize {
    let mut idx = 0usize;
    for i in 0..3 {
        let mut c = 0usize;
        for j in (i + 1)..4 {
            if ep[8 + j] < ep[8 + i] {
                c += 1;
            }
        }
        idx += c * FACT[3 - i];
    }
    idx
}

pub fn decode_perm4(mut idx: usize, p: &mut [u8; 4]) {
    let mut avail = [0u8, 1, 2, 3];
    for i in 0..4 {
        let f = FACT[3 - i];
        let d = idx / f;
        idx %= f;
        p[i] = avail[d];
        avail.copy_within(d + 1.., d);
    }
}

pub fn parity_of(p: &[u8; 8]) -> usize {
    let mut inv = 0usize;
    for i in 0..8 {
        for j in (i + 1)..8 {
            if p[j] < p[i] {
                inv += 1;
            }
        }
    }
    inv & 1
}

// Phase-2 moves: U,U2,U',D,D2,D',R2,F2,L2,B2 (10 moves of the subgroup).
pub const P2: [usize; 10] = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
pub const P2_FACE: [usize; 10] = [0, 0, 0, 3, 3, 3, 1, 2, 4, 5];

// ------------------------------------------------------------------ tables
pub static mut TWIST_MOVE: [i16; 2187 * 18] = [0; 2187 * 18];
pub static mut FLIP_MOVE: [i16; 2048 * 18] = [0; 2048 * 18];
pub static mut SLICE_MOVE: [u16; 495 * 18] = [0; 495 * 18];
pub static mut CORNER_MOVE10: [u16; 40320 * 10] = [0; 40320 * 10];
pub static mut EDGE_UD_MOVE10: [u16; 40320 * 10] = [0; 40320 * 10];
pub static mut EDGE_SLICE_MOVE10: [u8; 24 * 10] = [0; 24 * 10];
pub static mut PARITY_MOVE10: [u8; 10] = [0; 10];

pub static mut PRUN_TS: [i8; 2187 * 495] = [0; 2187 * 495];
pub static mut PRUN_FS: [i8; 2048 * 495] = [0; 2048 * 495];
pub static mut PRUN_CP: [i8; 40320 * 2] = [0; 40320 * 2];
pub static mut PRUN_E: [i8; 40320 * 24] = [0; 40320 * 24];
pub static mut PRUN_CS: [i8; 40320 * 24] = [0; 40320 * 24];
// Joint (twist, flip) pruning table: 2187*2048 entries. The separate
// twist/slice and flip/slice tables miss states that are far in twist AND
// flip at once; the joint table catches them and prunes phase 1 harder.
pub static mut PRUN_TF: [i8; 2187 * 2048] = [0; 2187 * 2048];
pub static mut USE_TF: u32 = 1;

pub static mut BFS_Q: [u32; 4481792] = [0; 4481792];

pub unsafe fn build_move_tables() {
    // The 18 moves.
    for f in 0..6 {
        let mut c = IDENTITY;
        for p in 0..3 {
            c = mul_cubie(&c, &BASIC[f]);
            let m = f * 3 + p;
            MOVE_CP[m] = c.cp;
            MOVE_CO[m] = c.co;
            MOVE_EP[m] = c.ep;
            MOVE_EO[m] = c.eo;
        }
    }
    let mut co = [0u8; 8];
    let mut eo = [0u8; 12];
    let mut ep = [0u8; 12];
    let mut cp = [0u8; 8];
    let mut pos = [0i32; 4];
    let mut p4 = [0u8; 4];
    for t in 0..2187 {
        decode_twist(t, &mut co);
        for m in 0..18 {
            let mut nc = [0u8; 8];
            for i in 0..8 {
                nc[i] = (co[MOVE_CP[m][i] as usize] + MOVE_CO[m][i]) % 3;
            }
            TWIST_MOVE[t * 18 + m] = twist_of(&nc) as i16;
        }
    }
    for f in 0..2048 {
        decode_flip(f, &mut eo);
        for m in 0..18 {
            let mut ne = [0u8; 12];
            for i in 0..12 {
                ne[i] = (eo[MOVE_EP[m][i] as usize] + MOVE_EO[m][i]) % 2;
            }
            FLIP_MOVE[f * 18 + m] = flip_of(&ne) as i16;
        }
    }
    for s in 0..495 {
        decode_slice(s, &mut pos);
        let mut u = 0u8;
        for p in 0..12 {
            let mut found = -1i32;
            for k in 0..4 {
                if pos[k] == p as i32 {
                    found = k as i32;
                }
            }
            if found >= 0 {
                ep[p] = (8 + found) as u8;
            } else {
                ep[p] = u;
                u += 1;
            }
        }
        for m in 0..18 {
            let mut ne = [0u8; 12];
            for i in 0..12 {
                ne[i] = ep[MOVE_EP[m][i] as usize];
            }
            SLICE_MOVE[s * 18 + m] = slice_of(&ne) as u16;
        }
    }
    for c in 0..40320 {
        decode_perm8(c, &mut cp);
        for i in 0..10 {
            let mv = P2[i];
            let mut nc = [0u8; 8];
            for j in 0..8 {
                nc[j] = cp[MOVE_CP[mv][j] as usize];
            }
            CORNER_MOVE10[c * 10 + i] = perm8_of(&nc) as u16;
        }
    }
    for e in 0..40320 {
        let mut ep8 = [0u8; 8];
        decode_perm8(e, &mut ep8);
        ep[0..8].copy_from_slice(&ep8);
        for p in 8..12 {
            ep[p] = p as u8;
        }
        for i in 0..10 {
            let mv = P2[i];
            let mut ne = [0u8; 12];
            for j in 0..12 {
                ne[j] = ep[MOVE_EP[mv][j] as usize];
            }
            EDGE_UD_MOVE10[e * 10 + i] = edge_ud_of(&ne) as u16;
        }
    }
    for s in 0..24 {
        decode_perm4(s, &mut p4);
        for p in 0..8 {
            ep[p] = p as u8;
        }
        for p in 0..4 {
            ep[8 + p] = 8 + p4[p];
        }
        for i in 0..10 {
            let mv = P2[i];
            let mut ne = [0u8; 12];
            for j in 0..12 {
                ne[j] = ep[MOVE_EP[mv][j] as usize];
            }
            EDGE_SLICE_MOVE10[s * 10 + i] = edge_slice_of(&ne) as u8;
        }
    }
    for i in 0..10 {
        let mv = P2[i];
        let mut cpm = [0u8; 8];
        cpm.copy_from_slice(&MOVE_CP[mv]);
        PARITY_MOVE10[i] = parity_of(&cpm) as u8;
    }
}

fn apply_ts(cur: usize, m: usize) -> usize {
    unsafe {
        let t = cur / 495;
        let s = cur % 495;
        TWIST_MOVE[t * 18 + m] as usize * 495 + SLICE_MOVE[s * 18 + m] as usize
    }
}

fn apply_fs(cur: usize, m: usize) -> usize {
    unsafe {
        let f = cur / 495;
        let s = cur % 495;
        FLIP_MOVE[f * 18 + m] as usize * 495 + SLICE_MOVE[s * 18 + m] as usize
    }
}

fn apply_tf(cur: usize, m: usize) -> usize {
    unsafe {
        let t = cur / 2048;
        let f = cur % 2048;
        TWIST_MOVE[t * 18 + m] as usize * 2048 + FLIP_MOVE[f * 18 + m] as usize
    }
}

fn apply_cp(cur: usize, i: usize) -> usize {
    unsafe {
        let c = cur / 2;
        let p = cur % 2;
        CORNER_MOVE10[c * 10 + i] as usize * 2 + (p ^ PARITY_MOVE10[i] as usize)
    }
}

fn apply_e(cur: usize, i: usize) -> usize {
    unsafe {
        let e = cur / 24;
        let s = cur % 24;
        EDGE_UD_MOVE10[e * 10 + i] as usize * 24 + EDGE_SLICE_MOVE10[s * 10 + i] as usize
    }
}

fn apply_cs(cur: usize, i: usize) -> usize {
    unsafe {
        let c = cur / 24;
        let s = cur % 24;
        CORNER_MOVE10[c * 10 + i] as usize * 24 + EDGE_SLICE_MOVE10[s * 10 + i] as usize
    }
}

unsafe fn bfs(table: *mut i8, size: usize, solved: usize, n_moves: usize, apply: fn(usize, usize) -> usize) {
    for i in 0..size {
        *table.add(i) = -1;
    }
    *table.add(solved) = 0;
    BFS_Q[0] = solved as u32;
    let mut head = 0usize;
    let mut tail = 1usize;
    while head < tail {
        let cur = BFS_Q[head] as usize;
        head += 1;
        let d = *table.add(cur);
        for i in 0..n_moves {
            let nxt = apply(cur, i);
            if *table.add(nxt) < 0 {
                *table.add(nxt) = d + 1;
                BFS_Q[tail] = nxt as u32;
                tail += 1;
            }
        }
    }
}

pub unsafe fn build_prune_tables() {
    bfs(PRUN_TS.as_mut_ptr(), 2187 * 495, SOLVED_SLICE, 18, apply_ts);
    bfs(PRUN_FS.as_mut_ptr(), 2048 * 495, SOLVED_SLICE, 18, apply_fs);
    bfs(PRUN_TF.as_mut_ptr(), 2187 * 2048, 0, 18, apply_tf);
    bfs(PRUN_CP.as_mut_ptr(), 40320 * 2, 0, 10, apply_cp);
    bfs(PRUN_E.as_mut_ptr(), 40320 * 24, 0, 10, apply_e);
    bfs(PRUN_CS.as_mut_ptr(), 40320 * 24, 0, 10, apply_cs);
}

// ------------------------------------------------------------------ search
pub static mut S_NODES: u64 = 0;
pub static mut S_LIMIT: u64 = 0;
pub static mut S_ABORTED: bool = false;
pub static mut PATH1: [u8; 24] = [0; 24];
pub static mut PATH2: [u8; 24] = [0; 24];
pub static mut FOUND_LEN2: i32 = -1;
pub static mut FOUND: [u8; 32] = [0; 32];
pub static mut FOUND_LEN: usize = 0;
pub static mut START: Cubie = Cubie {
    cp: [0; 8],
    co: [0; 8],
    ep: [0; 12],
    eo: [0; 12],
};
pub static mut TABLES_READY: u32 = 0;

pub fn is_solved(c: &Cubie) -> bool {
    for i in 0..8 {
        if c.cp[i] as usize != i || c.co[i] != 0 {
            return false;
        }
    }
    for i in 0..12 {
        if c.ep[i] as usize != i || c.eo[i] != 0 {
            return false;
        }
    }
    true
}

pub unsafe fn replay_phase2_coords(depth: usize) -> (usize, usize, usize, usize, usize) {
    let mut rc = START;
    for d in 0..depth {
        let m = PATH1[d] as usize;
        let mut ncp = [0u8; 8];
        let mut nco = [0u8; 8];
        let mut nep = [0u8; 12];
        let mut neo = [0u8; 12];
        for i in 0..8 {
            ncp[i] = rc.cp[MOVE_CP[m][i] as usize];
            nco[i] = (rc.co[MOVE_CP[m][i] as usize] + MOVE_CO[m][i]) % 3;
        }
        for i in 0..12 {
            nep[i] = rc.ep[MOVE_EP[m][i] as usize];
            neo[i] = (rc.eo[MOVE_EP[m][i] as usize] + MOVE_EO[m][i]) % 2;
        }
        rc.cp = ncp;
        rc.co = nco;
        rc.ep = nep;
        rc.eo = neo;
    }
    (
        perm8_of(&rc.cp),
        edge_ud_of(&rc.ep),
        edge_slice_of(&rc.ep),
        slice_of(&rc.ep),
        parity_of(&rc.cp),
    )
}

pub unsafe fn lb2c(cp: usize, eu: usize, es: usize, par: usize) -> i32 {
    let mut b = PRUN_CP[cp * 2 + par] as i32;
    let e = PRUN_E[eu * 24 + es] as i32;
    if e > b {
        b = e;
    }
    let f = PRUN_CS[cp * 24 + es] as i32;
    if f > b {
        b = f;
    }
    b
}

pub unsafe fn dfs2c(
    cp: usize,
    eu: usize,
    es: usize,
    sp: usize,
    par: usize,
    depth: i32,
    limit: i32,
    last_face: i32,
) -> bool {
    if S_ABORTED {
        return false;
    }
    S_NODES += 1;
    if S_NODES > S_LIMIT {
        S_ABORTED = true;
        return false;
    }
    if cp == 0 && eu == 0 && es == 0 && par == 0 {
        FOUND_LEN2 = depth;
        return true;
    }
    if depth + lb2c(cp, eu, es, par) > limit {
        return false;
    }
    if depth >= limit {
        return false;
    }
    for i in 0..10 {
        let f = P2_FACE[i] as i32;
        if f == last_face {
            continue;
        }
        if OPP[f as usize] as i32 == last_face && f < last_face {
            continue;
        }
        PATH2[depth as usize] = i as u8;
        if dfs2c(
            CORNER_MOVE10[cp * 10 + i] as usize,
            EDGE_UD_MOVE10[eu * 10 + i] as usize,
            EDGE_SLICE_MOVE10[es * 10 + i] as usize,
            SLICE_MOVE[sp * 18 + P2[i]] as usize,
            par ^ PARITY_MOVE10[i] as usize,
            depth + 1,
            limit,
            f,
        ) {
            return true;
        }
        if S_ABORTED {
            return false;
        }
    }
    false
}

pub unsafe fn solve_phase2c(coords: (usize, usize, usize, usize, usize), limit: i32) -> i32 {
    let lb = lb2c(coords.0, coords.1, coords.2, coords.4);
    let mut d = lb;
    while d <= limit {
        FOUND_LEN2 = -1;
        if dfs2c(coords.0, coords.1, coords.2, coords.3, coords.4, 0, d, -1) {
            return FOUND_LEN2;
        }
        if S_ABORTED {
            return -1;
        }
        d += 1;
    }
    -1
}

pub unsafe fn dfs1c(
    twist: usize,
    flip: usize,
    slice: usize,
    depth: i32,
    limit1: i32,
    total_limit: i32,
    last_face: i32,
) -> bool {
    if S_ABORTED {
        return false;
    }
    S_NODES += 1;
    if S_NODES > S_LIMIT {
        S_ABORTED = true;
        return false;
    }
    if twist == 0 && flip == 0 && slice == SOLVED_SLICE {
        let coords = replay_phase2_coords(depth as usize);
        let rem = total_limit - depth;
        if rem >= 0 {
            let d2 = solve_phase2c(coords, rem);
            if d2 >= 0 {
                for i in 0..depth as usize {
                    FOUND[i] = PATH1[i];
                }
                for i in 0..d2 as usize {
                    FOUND[depth as usize + i] = P2[PATH2[i] as usize] as u8;
                }
                FOUND_LEN = (depth + d2) as usize;
                return true;
            }
            if S_ABORTED {
                return false;
            }
        }
    }
    if depth >= limit1 {
        return false;
    }
    let lb1 = {
        let a = PRUN_TS[twist * 495 + slice] as i32;
        let b = PRUN_FS[flip * 495 + slice] as i32;
        let mut m = if a > b { a } else { b };
        if USE_TF == 1 {
            let c = PRUN_TF[twist * 2048 + flip] as i32;
            if c > m {
                m = c;
            }
        }
        m
    };
    if depth + lb1 > limit1 {
        return false;
    }
    if depth + lb1 > total_limit {
        return false;
    }
    for m in 0..18 {
        let f = (m / 3) as i32;
        if f == last_face {
            continue;
        }
        if OPP[f as usize] as i32 == last_face && f < last_face {
            continue;
        }
        PATH1[depth as usize] = m as u8;
        if dfs1c(
            TWIST_MOVE[twist * 18 + m] as usize,
            FLIP_MOVE[flip * 18 + m] as usize,
            SLICE_MOVE[slice * 18 + m] as usize,
            depth + 1,
            limit1,
            total_limit,
            f,
        ) {
            return true;
        }
        if S_ABORTED {
            return false;
        }
    }
    false
}

pub unsafe fn solve_cube_c(cube: &Cubie, total_limit: i32, node_limit: u64, max_p1: i32) -> bool {
    START = *cube;
    let t0 = twist_of(&cube.co);
    let f0 = flip_of(&cube.eo);
    let s0 = slice_of(&cube.ep);
    S_NODES = 0;
    S_LIMIT = node_limit;
    S_ABORTED = false;
    FOUND_LEN = 0;
    let lb1 = {
        let a = PRUN_TS[t0 * 495 + s0] as i32;
        let b = PRUN_FS[f0 * 495 + s0] as i32;
        let mut m = if a > b { a } else { b };
        if USE_TF == 1 {
            let c = PRUN_TF[t0 * 2048 + f0] as i32;
            if c > m {
                m = c;
            }
        }
        m
    };
    let mut d1 = lb1;
    while d1 <= max_p1 {
        if dfs1c(t0, f0, s0, 0, d1, total_limit, -1) {
            return true;
        }
        if S_ABORTED {
            return false;
        }
        d1 += 1;
    }
    false
}

// ------------------------------------------------------------------ API
// Input buffer layout (40 bytes): cp[8], co[8], ep[12], eo[12].
// Output buffer: FOUND moves (bytes 0..FOUND_LEN).
#[no_mangle]
pub extern "C" fn init_tables() {
    unsafe {
        build_move_tables();
        build_prune_tables();
        TABLES_READY = 1;
    }
}

#[no_mangle]
pub extern "C" fn tables_ready() -> u32 {
    unsafe { TABLES_READY }
}

/// Enable (1) or disable (0) the joint twist x flip pruning table.
/// Used for A/B measurement; the shipped solver leaves it enabled.
#[no_mangle]
pub extern "C" fn set_use_tf(v: u32) {
    unsafe {
        USE_TF = v;
    }
}

#[no_mangle]
pub extern "C" fn out_ptr() -> *mut u8 {
    unsafe { FOUND.as_mut_ptr() }
}

#[no_mangle]
pub extern "C" fn nodes_used() -> u64 {
    unsafe { S_NODES }
}

/// Phase-1 (distance to G1) lower bound for a cube, from the joint
/// twist x flip table. Used by the v4 driver to screen pre-moves.
#[no_mangle]
pub extern "C" fn h_phase1(in_ptr: *const u8) -> i32 {
    unsafe {
        let mut cube = Cubie::default();
        for i in 0..8 {
            cube.cp[i] = *in_ptr.add(i);
            cube.co[i] = *in_ptr.add(8 + i);
        }
        for i in 0..12 {
            cube.ep[i] = *in_ptr.add(16 + i);
            cube.eo[i] = *in_ptr.add(28 + i);
        }
        let twist = twist_of(&cube.co);
        let flip = flip_of(&cube.eo);
        let slice = slice_of(&cube.ep);
        let a = PRUN_TS[twist * 495 + slice] as i32;
        let b = PRUN_FS[flip * 495 + slice] as i32;
        let mut m = if a > b { a } else { b };
        if USE_TF == 1 {
            let c = PRUN_TF[twist * 2048 + flip] as i32;
            if c > m {
                m = c;
            }
        }
        m
    }
}

/// Solve one cube. Returns the solution length (0 = already solved),
/// or -1 when the node budget runs out (or no solution within the limits).
/// The solution moves (0..17) are written to the out buffer.
#[no_mangle]
pub extern "C" fn solve(in_ptr: *const u8, total_limit: u32, node_limit: u64, max_p1: u32) -> i32 {
    unsafe {
        let mut cube = Cubie::default();
        for i in 0..8 {
            cube.cp[i] = *in_ptr.add(i);
            cube.co[i] = *in_ptr.add(8 + i);
        }
        for i in 0..12 {
            cube.ep[i] = *in_ptr.add(16 + i);
            cube.eo[i] = *in_ptr.add(28 + i);
        }
        if is_solved(&cube) {
            FOUND_LEN = 0;
            return 0;
        }
        if solve_cube_c(&cube, total_limit as i32, node_limit, max_p1 as i32) {
            FOUND_LEN as i32
        } else {
            -1
        }
    }
}
