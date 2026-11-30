// Rubik's Cube solver v3 — an original implementation of Kociemba's
// two-phase algorithm, written from the public description of the algorithm
// and the kit's cube convention (facelet order U,R,F,D,L,B;
// move = face*3 + power). No code is copied from the house baseline.
//
// v3 vs v2: the search core is compiled to WebAssembly (our own Rust code
// in solver/, same tables and search as the JS v2) for speed; every cube is
// solved in 6 views (3 axis pairs x 2 flips) and with NISS (the inverse
// cube is solved too, its solution mapped back — a different solution
// structure the direct search cannot reach); pass 2 improves round by
// round with escalating node caps, most valuable move first. Budgets are
// node counts only, never the clock, so two runs are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie model
const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of each face
// The six basic face turns (U,R,F,D,L,B), as cubie permutations + orientation
// deltas, in the kit's convention: new = state * move, i.e.
//   cp[to] = state.cp[m.cp[to]], co[to] = (state.co[m.cp[to]] + m.co[to]) % 3
//   ep[to] = state.ep[m.ep[to]], eo[to] = (state.eo[m.ep[to]] + m.eo[to]) % 2
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function mulCubie(a, b) { // returns a * b under the convention above
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
const IDENTITY = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
// The 18 moves: move number m = face*3 + power (0 quarter, 1 half, 2 counter).
const MOVE = [];
for (let f = 0; f < 6; f++) {
  let c = IDENTITY;
  for (let p = 0; p < 3; p++) { c = mulCubie(c, BASIC[f]); MOVE.push(c); }
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m) => { const p = m % 3; return m - p + (p === 1 ? 1 : p === 0 ? 2 : 0); };

// ------------------------------------------------------------------ tables
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const c12 = (n, k) => (n < k || k < 0 || n < 0 ? 0 : CNK[n][k]);

// Twist: base-3 digits of co[0..6]; co[7] follows from the sum mod 3.
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function decodeTwist(t, co) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
// Flip: base-2 digits of eo[0..10]; eo[11] follows from the sum mod 2.
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function decodeFlip(f, eo) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f & 1; s += eo[i]; f >>= 1; }
  eo[11] = s % 2;
}
// Slice: which 4 of the 12 edge positions hold a slice edge (id 8..11),
// combinadic index. Solved positions {8,9,10,11} give 494.
function sliceOf(ep) {
  const pos = [];
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) pos.push(p);
  return c12(pos[0], 1) + c12(pos[1], 2) + c12(pos[2], 3) + c12(pos[3], 4);
}
const SOLVED_SLICE = 494;
function decodeSlice(idx, pos) {
  let rem = idx;
  for (let k = 4; k >= 1; k--) {
    let n = k - 1;
    while (c12(n + 1, k) <= rem) n++;
    pos[4 - k] = n; rem -= c12(n, k);
  }
  pos.sort((a, b) => a - b);
}
// Corner permutation: Lehmer code of cp.
function perm8Of(p) {
  let idx = 0;
  for (let i = 0; i < 7; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function decodePerm8(idx, p) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i]; const d = (idx / f) | 0; idx %= f;
    p[i] = avail.splice(d, 1)[0];
  }
}
// Edge permutation of the 8 U/D edges (positions 0..7): Lehmer code.
function edgeUDOf(ep) {
  let idx = 0;
  for (let i = 0; i < 7; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
// Permutation of the 4 slice edges (positions 8..11): Lehmer code over 4.
function edgeSliceOf(ep) {
  let idx = 0;
  for (let i = 0; i < 3; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}
function decodePerm4(idx, p) {
  const avail = [0, 1, 2, 3];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i]; const d = (idx / f) | 0; idx %= f;
    p[i] = avail.splice(d, 1)[0];
  }
}
function parityOf(p) {
  let inv = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (p[j] < p[i]) inv++;
  return inv & 1;
}

// ------------------------------------------------------------ move tables
// Phase-2 moves: U,U2,U',D,D2,D',R2,F2,L2,B2 (10 moves of the subgroup).
const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const P2_FACE = P2.map((m) => (m / 3) | 0);

let twistMove, flipMove, sliceMove; // [coord][18]
let cornerMove10, edgeUDMove10, edgeSliceMove10, parityMove10; // [coord][10]
let prunTS, prunFS, prunCP, prunE, prunCS;

function buildMoveTables() {
  twistMove = new Int16Array(2187 * 18);
  flipMove = new Int16Array(2048 * 18);
  sliceMove = new Uint16Array(495 * 18);
  cornerMove10 = new Uint16Array(40320 * 10);
  edgeUDMove10 = new Uint16Array(40320 * 10);
  edgeSliceMove10 = new Uint8Array(24 * 10);
  parityMove10 = new Uint8Array(10);
  const co = new Array(8); const eo = new Array(12); const ep = new Array(12);
  const cp = new Array(8); const pos = new Array(4); const p4 = new Array(4);
  for (let t = 0; t < 2187; t++) {
    decodeTwist(t, co);
    for (let m = 0; m < 18; m++) {
      const mc = MOVE[m];
      const nc = new Array(8);
      for (let i = 0; i < 8; i++) nc[i] = (co[mc.cp[i]] + mc.co[i]) % 3;
      twistMove[t * 18 + m] = twistOf(nc);
    }
  }
  for (let f = 0; f < 2048; f++) {
    decodeFlip(f, eo);
    for (let m = 0; m < 18; m++) {
      const mc = MOVE[m];
      const ne = new Array(12);
      for (let i = 0; i < 12; i++) ne[i] = (eo[mc.ep[i]] + mc.eo[i]) % 2;
      flipMove[f * 18 + m] = flipOf(ne);
    }
  }
  for (let s = 0; s < 495; s++) {
    decodeSlice(s, pos);
    for (let p = 0; p < 12; p++) ep[p] = -1;
    let u = 0;
    for (let p = 0; p < 12; p++) {
      if (pos.includes(p)) ep[p] = 8 + pos.indexOf(p);
      else ep[p] = u++;
    }
    for (let m = 0; m < 18; m++) {
      const mc = MOVE[m];
      const ne = new Array(12);
      for (let i = 0; i < 12; i++) ne[i] = ep[mc.ep[i]];
      sliceMove[s * 18 + m] = sliceOf(ne);
    }
  }
  for (let c = 0; c < 40320; c++) {
    decodePerm8(c, cp);
    for (let i = 0; i < 10; i++) {
      const mc = MOVE[P2[i]];
      const nc = new Array(8);
      for (let j = 0; j < 8; j++) nc[j] = cp[mc.cp[j]];
      cornerMove10[c * 10 + i] = perm8Of(nc);
    }
  }
  for (let e = 0; e < 40320; e++) {
    decodePerm8(e, ep); // reuse as the 8 U/D edge ids at positions 0..7
    for (let p = 8; p < 12; p++) ep[p] = p;
    for (let i = 0; i < 10; i++) {
      const mc = MOVE[P2[i]];
      const ne = new Array(12);
      for (let j = 0; j < 12; j++) ne[j] = ep[mc.ep[j]];
      edgeUDMove10[e * 10 + i] = edgeUDOf(ne);
    }
  }
  for (let s = 0; s < 24; s++) {
    decodePerm4(s, p4);
    for (let p = 0; p < 8; p++) ep[p] = p;
    for (let p = 0; p < 4; p++) ep[8 + p] = 8 + p4[p];
    for (let i = 0; i < 10; i++) {
      const mc = MOVE[P2[i]];
      const ne = new Array(12);
      for (let j = 0; j < 12; j++) ne[j] = ep[mc.ep[j]];
      edgeSliceMove10[s * 10 + i] = edgeSliceOf(ne);
    }
  }
  for (let i = 0; i < 10; i++) parityMove10[i] = parityOf(MOVE[P2[i]].cp);
}

// --------------------------------------------------------- pruning tables
// BFS from the solved coordinate; -1 = unvisited. All depths fit in int8.
function bfsPrune(table, size, solvedIdx, moves, apply) {
  table.fill(-1);
  const q = new Int32Array(size);
  let head = 0; let tail = 0;
  table[solvedIdx] = 0; q[tail++] = solvedIdx;
  while (head < tail) {
    const cur = q[head++];
    const d = table[cur];
    for (let i = 0; i < moves; i++) {
      const nxt = apply(cur, i);
      if (table[nxt] < 0) { table[nxt] = d + 1; q[tail++] = nxt; }
    }
  }
}

function buildPruneTables() {
  prunTS = new Int8Array(2187 * 495);
  bfsPrune(prunTS, 2187 * 495, SOLVED_SLICE, 18, (cur, m) => {
    const t = (cur / 495) | 0; const s = cur % 495;
    return twistMove[t * 18 + m] * 495 + sliceMove[s * 18 + m];
  });
  prunFS = new Int8Array(2048 * 495);
  bfsPrune(prunFS, 2048 * 495, SOLVED_SLICE, 18, (cur, m) => {
    const f = (cur / 495) | 0; const s = cur % 495;
    return flipMove[f * 18 + m] * 495 + sliceMove[s * 18 + m];
  });
  prunCP = new Int8Array(40320 * 2);
  bfsPrune(prunCP, 40320 * 2, 0, 10, (cur, i) => {
    const c = (cur / 2) | 0; const p = cur % 2;
    return cornerMove10[c * 10 + i] * 2 + (p ^ parityMove10[i]);
  });
  prunE = new Int8Array(40320 * 24);
  bfsPrune(prunE, 40320 * 24, 0, 10, (cur, i) => {
    const e = (cur / 24) | 0; const s = cur % 24;
    return edgeUDMove10[e * 10 + i] * 24 + edgeSliceMove10[s * 10 + i];
  });
  prunCS = new Int8Array(40320 * 24);
  bfsPrune(prunCS, 40320 * 24, 0, 10, (cur, i) => {
    const c = (cur / 24) | 0; const s = cur % 24;
    return cornerMove10[c * 10 + i] * 24 + edgeSliceMove10[s * 10 + i];
  });
}

// ----------------------------------------------------------- facelet input
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
function isSolvedCubie(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ------------------------------------------------------------------- search
// ---- v2 coordinate search ----
// Replay the phase-1 path (path1[0..depth)) from the start cubie to obtain
// the phase-2 coordinates at the subgroup leaf.
const RC = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
const _rcp = new Array(8); const _rco = new Array(8);
const _rep = new Array(12); const _reo = new Array(12);
let startCube = null;
function replayPhase2Coords(depth) {
  for (let i = 0; i < 8; i++) { RC.cp[i] = startCube.cp[i]; RC.co[i] = startCube.co[i]; }
  for (let i = 0; i < 12; i++) { RC.ep[i] = startCube.ep[i]; RC.eo[i] = startCube.eo[i]; }
  for (let d = 0; d < depth; d++) {
    const mc = MOVE[path1[d]];
    for (let i = 0; i < 8; i++) { _rcp[i] = RC.cp[mc.cp[i]]; _rco[i] = (RC.co[mc.cp[i]] + mc.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { _rep[i] = RC.ep[mc.ep[i]]; _reo[i] = (RC.eo[mc.ep[i]] + mc.eo[i]) % 2; }
    for (let i = 0; i < 8; i++) { RC.cp[i] = _rcp[i]; RC.co[i] = _rco[i]; }
    for (let i = 0; i < 12; i++) { RC.ep[i] = _rep[i]; RC.eo[i] = _reo[i]; }
  }
  return {
    cp: perm8Of(RC.cp), eu: edgeUDOf(RC.ep), es: edgeSliceOf(RC.ep),
    sp: sliceOf(RC.ep), par: parityOf(RC.cp),
  };
}
function lb2c(cp, eu, es, sp, par) {
  let b = prunCP[cp * 2 + par];
  const e = prunE[eu * 24 + es];
  if (e > b) b = e;
  const f = prunCS[cp * 24 + es];
  if (f > b) b = f;
  return b;
}
function dfs2c(cp, eu, es, sp, par, depth, limit, lastFace) {
  if (S.aborted) return false;
  S.nodes++;
  if (S.nodes > S.limit) { S.aborted = true; return false; }
  if (cp === 0 && eu === 0 && es === 0 && par === 0) { foundLen2 = depth; return true; }
  if (depth + lb2c(cp, eu, es, sp, par) > limit) return false;
  if (depth >= limit) return false;
  for (let i = 0; i < 10; i++) {
    const f = P2_FACE[i];
    if (f === lastFace) continue;
    if (OPP[f] === lastFace && f < lastFace) continue;
    path2[depth] = i;
    if (dfs2c(cornerMove10[cp * 10 + i], edgeUDMove10[eu * 10 + i],
      edgeSliceMove10[es * 10 + i], sliceMove[sp * 18 + P2[i]],
      par ^ parityMove10[i], depth + 1, limit, f)) return true;
    if (S.aborted) return false;
  }
  return false;
}
function solvePhase2c(coords, limit) {
  const lb = lb2c(coords.cp, coords.eu, coords.es, coords.sp, coords.par);
  for (let d = lb; d <= limit; d++) {
    foundLen2 = -1;
    if (dfs2c(coords.cp, coords.eu, coords.es, coords.sp, coords.par, 0, d, -1)) return foundLen2;
    if (S.aborted) return -1;
  }
  return -1;
}
function dfs1c(twist, flip, slice, depth, limit1, totalLimit, lastFace) {
  if (S.aborted) return false;
  S.nodes++;
  if (S.nodes > S.limit) { S.aborted = true; return false; }
  if (twist === 0 && flip === 0 && slice === SOLVED_SLICE) {
    const coords = replayPhase2Coords(depth);
    const rem = totalLimit - depth;
    if (rem >= 0) {
      const d2 = solvePhase2c(coords, rem);
      if (d2 >= 0) {
        foundMoves = [];
        for (let i = 0; i < depth; i++) foundMoves.push(path1[i]);
        for (let i = 0; i < d2; i++) foundMoves.push(P2[path2[i]]);
        return true;
      }
      if (S.aborted) return false;
    }
  }
  if (depth >= limit1) return false;
  const lb1 = Math.max(prunTS[twist * 495 + slice], prunFS[flip * 495 + slice]);
  if (depth + lb1 > limit1) return false;
  if (depth + lb1 > totalLimit) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (OPP[f] === lastFace && f < lastFace) continue;
    path1[depth] = m;
    if (dfs1c(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m],
      depth + 1, limit1, totalLimit, f)) return true;
    if (S.aborted) return false;
  }
  return false;
}
function solveCubeC(cube, totalLimit, nodeLimit, maxLimit1) {
  if (isSolvedCubie(cube)) return [];
  startCube = cube;
  const t0 = twistOf(cube.co), f0 = flipOf(cube.eo), s0 = sliceOf(cube.ep);
  S.nodes = 0; S.limit = nodeLimit; S.aborted = false;
  foundMoves = null;
  const lb1 = Math.max(prunTS[t0 * 495 + s0], prunFS[f0 * 495 + s0]);
  for (let d1 = lb1; d1 <= maxLimit1; d1++) {
    if (dfs1c(t0, f0, s0, 0, d1, totalLimit, -1)) return foundMoves;
    if (S.aborted) return null;
  }
  return null;
}

// Shared search state; the node counter is the only budget — never the clock.
const S = { nodes: 0, limit: 0, aborted: false };
const path1 = new Array(24); // phase-1 moves (numbers 0..17)
const path2 = new Array(24); // phase-2 moves (indices into P2)
let foundLen2 = -1;

let foundMoves = null; // full solution (move numbers) once found

// --- whole-cube rotations on facelet strings (3D model of the kit net) ---
function posOf(idx) {
  const f = (idx / 9) | 0, r = ((idx % 9) / 3) | 0, c = idx % 3;
  if (f === 0) return [c - 1, 1, r - 1];
  if (f === 1) return [1, 1 - r, 1 - c];
  if (f === 2) return [c - 1, 1 - r, 1];
  if (f === 3) return [c - 1, -1, 1 - r];
  if (f === 4) return [-1, 1 - r, c - 1];
  return [1 - c, 1 - r, -1];
}
function normalOf(idx) {
  const f = (idx / 9) | 0;
  return [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]][f];
}
const _key = (p) => p.join(',');
const _byPN = new Map();
for (let i = 0; i < 54; i++) _byPN.set(_key(posOf(i)) + '|' + _key(normalOf(i)), i);
function rotPerm(fn) {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p2 = fn(posOf(i)), n2 = fn(normalOf(i));
    perm[_byPN.get(_key(p2) + '|' + _key(n2))] = i;
  }
  return perm;
}
function rotateString(s, perm) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = s[perm[i]];
  return out.join('');
}
function relabel(s) {
  const rename = {};
  for (let f = 0; f < 6; f++) rename[s[9 * f + 4]] = FACES[f];
  return [...s].map((ch) => rename[ch]).join('');
}
// Map axis-frame moves back to the original frame. `rot` is the rotated
// (not yet relabelled) facelet string of this cube.
function unmapMoves(moves, rot) {
  const rename = {};
  for (let f = 0; f < 6; f++) rename[rot[9 * f + 4]] = FACES[f];
  const inv = {};
  for (const [k, v] of Object.entries(rename)) inv[v] = k;
  return moves.map((m) => {
    const f = (m / 3) | 0, pw = m % 3;
    return FACES.indexOf(inv[FACES[f]]) * 3 + pw;
  });
}
// Replay moves on a cubie state; true when solved.
function verifyMoves(cube, moves) {
  const cp = cube.cp.slice(), co = cube.co.slice(), ep = cube.ep.slice(), eo = cube.eo.slice();
  const tc = new Array(8), to = new Array(8), te = new Array(12), tn = new Array(12);
  for (const m of moves) {
    const mc = MOVE[m];
    for (let i = 0; i < 8; i++) { tc[i] = cp[mc.cp[i]]; to[i] = (co[mc.cp[i]] + mc.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { te[i] = ep[mc.ep[i]]; tn[i] = (eo[mc.ep[i]] + mc.eo[i]) % 2; }
    for (let i = 0; i < 8; i++) { cp[i] = tc[i]; co[i] = to[i]; }
    for (let i = 0; i < 12; i++) { ep[i] = te[i]; eo[i] = tn[i]; }
  }
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// ------------------------------------------------------------------ driver
// v3 driver: WASM search core + 6 views + NISS, pass 1 secures a solution
// on every cube, pass 2 improves round by round with escalating node caps.
// Budgets are node counts only - never the clock - so runs are byte-identical.
import { fileURLToPath } from 'node:url';
import { dirname } from 'node:path';

const PAR_EST = 15; // scrambles are 16-18 moves, so par is 14-16; 15 is the ordering estimate
const MAX_TOTAL = 22;
const PASS1_CAP = 2000000;
const PASS1_P1 = 13;
const P2_P1 = 18;
// Grader CPU does ~15M nodes/s (v3: 350M nodes in 22.7s wall), so 600M
// nodes + ~2s table init stays under ~41s of the 60s wall (U40 margin).
// 600M scores the same as 700M on practice (727,974) and fresh (736,275).
const TOTAL_BUDGET = 600000000;
const CAPS = [5000000, 15000000, 50000000];
// v4 pre-moves: a short pre-move can unlock a much better G1 entry.
// Budget is bounded separately so pass 2 keeps most of the nodes.
const PRE_BUDGET = 100000000;
const PRE_CAP = 5000000;
const PRE_TOP = 2;

function pointsOf(len, par) {
  if (len === null) return 0;
  return 200 + 800 * Math.min(1, par / len) ** 2;
}

// --- 6 views: 3 axis pairs x 2 flips (rotations about X and Z) ---
const VIEW_PERMS = [
  [...Array(54).keys()], // U/D as given
  rotPerm(([x, y, z]) => [x, -y, -z]), // U/D flipped (D on top)
  rotPerm(([x, y, z]) => [-y, x, z]), // R/L axis -> U/D
  rotPerm(([x, y, z]) => [y, -x, z]), // R/L axis -> U/D, flipped
  rotPerm(([x, y, z]) => [x, -z, y]), // F/B axis -> U/D
  rotPerm(([x, y, z]) => [x, z, -y]), // F/B axis -> U/D, flipped
];

// --- inverse cube (NISS): invert permutation, negate orientations ---
function inverseCubie(cube) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const j = cube.cp[i]; cp[j] = i; co[j] = (3 - cube.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = cube.ep[i]; ep[j] = i; eo[j] = cube.eo[i]; }
  return { cp, co, ep, eo };
}

// --- WASM search core ---
const __dir = dirname(fileURLToPath(import.meta.url));
const __wasmBytes = readFileSync(join(__dir, 'solver.wasm'));
const __wasm = await WebAssembly.instantiate(__wasmBytes, {});
const __mem = new Uint8Array(__wasm.instance.exports.memory.buffer);
const __IN = __mem.byteLength - 1024;
const __OUT = __wasm.instance.exports.out_ptr();
__wasm.instance.exports.init_tables();
if (process.env.NO_TF) __wasm.instance.exports.set_use_tf(0);

function wasmSolve(cube, total, cap, maxP1) {
  for (let i = 0; i < 8; i++) { __mem[__IN + i] = cube.cp[i]; __mem[__IN + 8 + i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { __mem[__IN + 16 + i] = cube.ep[i]; __mem[__IN + 28 + i] = cube.eo[i]; }
  const len = __wasm.instance.exports.solve(__IN, total, BigInt(cap), maxP1);
  const nodes = Number(__wasm.instance.exports.nodes_used());
  if (len < 0) return { moves: null, nodes };
  const moves = [];
  for (let i = 0; i < len; i++) moves.push(__mem[__OUT + i]);
  return { moves, nodes };
}

// Phase-1 lower bound (distance to G1) for pre-move screening.
function wasmH(cube) {
  for (let i = 0; i < 8; i++) { __mem[__IN + i] = cube.cp[i]; __mem[__IN + 8 + i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { __mem[__IN + 16 + i] = cube.ep[i]; __mem[__IN + 28 + i] = cube.eo[i]; }
  return __wasm.instance.exports.h_phase1(__IN);
}

// Apply a move sequence to a cubie, returning the new state.
function applyMoves(cube, moves) {
  const cp = cube.cp.slice(), co = cube.co.slice(), ep = cube.ep.slice(), eo = cube.eo.slice();
  const tc = new Array(8), to = new Array(8), te = new Array(12), tn = new Array(12);
  for (const m of moves) {
    const mc = MOVE[m];
    for (let i = 0; i < 8; i++) { tc[i] = cp[mc.cp[i]]; to[i] = (co[mc.cp[i]] + mc.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { te[i] = ep[mc.ep[i]]; tn[i] = (eo[mc.ep[i]] + mc.eo[i]) % 2; }
    for (let i = 0; i < 8; i++) { cp[i] = tc[i]; co[i] = to[i]; }
    for (let i = 0; i < 12; i++) { ep[i] = te[i]; eo[i] = tn[i]; }
  }
  return { cp, co, ep, eo };
}

// Merge adjacent same-face moves (U+U=U2, U+U'=cancel, ...). Only shrinks.
function simplifyMoves(moves) {
  const out = [];
  for (const m of moves) {
    if (out.length > 0 && (out[out.length - 1] / 3 | 0) === (m / 3 | 0)) {
      const prev = out.pop();
      const turns = ((prev % 3) + 1 + (m % 3) + 1) % 4;
      if (turns !== 0) out.push((prev / 3 | 0) * 3 + (turns - 1));
    } else {
      out.push(m);
    }
  }
  return out;
}

// All pre-move sequences of length 1..3 with move pruning (no same face
// twice in a row, no opposite-face-after-face in canonical order).
function genPreMoves() {
  const seqs = [];
  for (let m = 0; m < 18; m++) seqs.push([m]);
  for (let m = 0; m < 18; m++) {
    for (let n = 0; n < 18; n++) {
      const f = (m / 3) | 0, g = (n / 3) | 0;
      if (g === f) continue;
      if (OPP[g] === f && g < f) continue;
      seqs.push([m, n]);
      for (let o = 0; o < 18; o++) {
        const h = (o / 3) | 0;
        if (h === g) continue;
        if (OPP[h] === g && h < g) continue;
        seqs.push([m, n, o]);
      }
    }
  }
  return seqs;
}

// Solve one cube, direct + NISS, returning moves in the SAME frame as
// the input cube (view frame). Used by the pre-move stage, which must
// combine the pre-move and the solution in one frame before mapping back.
function solveFrame(cube, total, cap, maxP1) {
  let best = null;
  const direct = wasmSolve(cube, total, cap, maxP1);
  let nodes = direct.nodes;
  if (direct.moves !== null && verifyMoves(cube, direct.moves)) best = direct.moves;
  const inv = inverseCubie(cube);
  const invSol = wasmSolve(inv, total, cap, maxP1);
  nodes += invSol.nodes;
  if (invSol.moves !== null) {
    const mapped = invSol.moves.slice().reverse().map(invMove);
    if (verifyMoves(cube, mapped) && (best === null || mapped.length < best.length)) best = mapped;
  }
  return { moves: best, nodes };
}

// Solve one cube in one view, direct + NISS; returns the shorter verified
// solution in the ORIGINAL frame, or null. `cube` is the view-frame cube
// (solutions are verified in the view frame, then mapped back with `rot`,
// the view's rotated (not yet relabelled) facelet string).
function solveView(cube, rot, total, cap, maxP1) {
  let best = null;
  const direct = wasmSolve(cube, total, cap, maxP1);
  let nodes = direct.nodes;
  if (direct.moves !== null && verifyMoves(cube, direct.moves)) {
    best = unmapMoves(direct.moves, rot);
  }
  const inv = inverseCubie(cube);
  const invSol = wasmSolve(inv, total, cap, maxP1);
  nodes += invSol.nodes;
  if (invSol.moves !== null) {
    const mapped = invSol.moves.slice().reverse().map(invMove);
    if (verifyMoves(cube, mapped)) {
      const moves = unmapMoves(mapped, rot);
      if (best === null || moves.length < best.length) best = moves;
    }
  }
  return { moves: best, nodes };
}

async function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const cubes = [];
  for (let k = 0; k < ids.length; k++) {
    const text = readFileSync(join(I, ids[k], 'cube.txt'), 'utf8').trim();
    const cube = fromFacelets(text);
    const par = PAR_EST;
    // The same cube in 6 views (relabelled so centres are canonical).
    const views = VIEW_PERMS.map((perm) => {
      const rot = rotateString(text, perm);
      return { rot, cube: fromFacelets(relabel(rot)) };
    });
    cubes.push({ id: ids[k], cube, par, views });
  }
  const best = new Array(cubes.length).fill(null); // {moves (orig frame), len, view}
  let used = 0;
  // Pass 1: secure a solution for every cube, best view wins.
  for (let i = 0; i < cubes.length; i++) {
    for (let a = 0; a < 6; a++) {
      if (cubes[i].views[a].cube === null) continue;
      const r = solveView(cubes[i].views[a].cube, cubes[i].views[a].rot, MAX_TOTAL, PASS1_CAP, PASS1_P1);
      used += r.nodes;
      if (r.moves !== null && (best[i] === null || r.moves.length < best[i].len)) {
        best[i] = { moves: r.moves, len: r.moves.length, view: a };
      }
    }
    if (best[i] === null) {
      // Safety net: one long attempt on the identity view.
      const r = solveView(cubes[i].cube, cubes[i].views[0].rot, MAX_TOTAL, 50000000, 18);
      used += r.nodes;
      if (r.moves !== null) best[i] = { moves: r.moves, len: r.moves.length, view: 0 };
    }
  }

  // v4 pre-move stage: try short pre-moves on every view of each cube.
  // A pre-move P turns the cube into P(C); a solution S for P(C) gives
  // P ++ S for C (simplified, so same-face joins can only shorten it).
  // Pre-moves are screened by the phase-1 bound (cheap) across all views;
  // only the best few get a real solve. Bounded by PRE_BUDGET, skipped
  // with NO_PRE=1.
  if (!process.env.NO_PRE) {
    const preSeqs = genPreMoves();
    let preUsed = 0;
    for (let i = 0; i < cubes.length && preUsed < PRE_BUDGET; i++) {
      if (best[i] === null || best[i].len <= 16) continue;
      const scored = [];
      for (let a = 0; a < 6; a++) {
        const vcube = cubes[i].views[a].cube;
        if (vcube === null) continue;
        for (const seq of preSeqs) {
          const pc = applyMoves(vcube, seq);
          scored.push({ view: a, seq, h: wasmH(pc) });
        }
      }
      scored.sort((x, y) => x.h - y.h || x.seq.length - y.seq.length);
      const seen = new Set();
      let triedPre = 0;
      for (const cand of scored) {
        if (triedPre >= PRE_TOP || preUsed >= PRE_BUDGET) break;
        const key = cand.view + ':' + cand.seq.join(',');
        if (seen.has(key)) continue;
        seen.add(key);
        triedPre++;
        const target = best[i].len - 1 - cand.seq.length;
        if (target < 1) continue;
        const vcube = cubes[i].views[cand.view].cube;
        const pc = applyMoves(vcube, cand.seq);
        const cap = Math.min(PRE_CAP, PRE_BUDGET - preUsed);
        const r = solveFrame(pc, target, cap, P2_P1);
        preUsed += r.nodes;
        used += r.nodes;
        if (r.moves !== null) {
          const full = simplifyMoves(cand.seq.concat(r.moves));
          if (verifyMoves(vcube, full) && full.length < best[i].len) {
            best[i] = { moves: unmapMoves(full, cubes[i].views[cand.view].rot), len: full.length, view: cand.view };
          }
        }
      }
    }
  }

  // Pass 2: improve, round by round, caps escalating. Each (cube, view,
  // level, target) is tried at most once - the search is deterministic,
  // so a retry would reproduce the identical aborted search.
  const tried = new Set();
  for (let level = 0; level < CAPS.length && used < TOTAL_BUDGET; level++) {
    let improved = true;
    while (improved && used < TOTAL_BUDGET) {
      improved = false;
      const order = cubes.map((c, i) => i)
        .filter((i) => best[i] !== null && best[i].len > 14)
        .sort((a, b) => {
          const ga = pointsOf(best[a].len - 1, cubes[a].par) - pointsOf(best[a].len, cubes[a].par);
          const gb = pointsOf(best[b].len - 1, cubes[b].par) - pointsOf(best[b].len, cubes[b].par);
          return gb - ga || best[b].len - best[a].len;
        });
      for (const i of order) {
        if (used >= TOTAL_BUDGET) break;
        if (best[i] === null || best[i].len <= 14) continue;
        const target = best[i].len - 1;
        const viewOrder = [best[i].view, 0, 1, 2, 3, 4, 5].filter((v, k, arr) => arr.indexOf(v) === k);
        for (const a of viewOrder) {
          if (used >= TOTAL_BUDGET) break;
          const key = `${i}:${a}:${level}:${target}`;
          if (tried.has(key)) continue;
          tried.add(key);
          if (cubes[i].views[a].cube === null) continue;
          const cap = Math.min(CAPS[level], TOTAL_BUDGET - used);
          if (cap < 100000) break;
          const r = solveView(cubes[i].views[a].cube, cubes[i].views[a].rot, target, cap, P2_P1);
          used += r.nodes;
          if (r.moves !== null && r.moves.length < best[i].len) {
            best[i] = { moves: r.moves, len: r.moves.length, view: a };
            improved = true;
            break;
          }
        }
      }
    }
  }
  for (let i = 0; i < cubes.length; i++) {
    mkdirSync(join(O, cubes[i].id), { recursive: true });
    const text = best[i] === null ? '' : best[i].moves.map(moveName).join(' ');
    writeFileSync(join(O, cubes[i].id, 'solution.txt'), text + '\n');
  }
}

main();
