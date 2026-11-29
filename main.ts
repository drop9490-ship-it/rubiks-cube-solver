// Rubik's Cube solver — an original implementation of Kociemba's two-phase
// algorithm, written from the public description of the algorithm and the
// kit's cube convention (facelet order U,R,F,D,L,B; move = face*3 + power).
// No code is copied from the house baseline.
//
// Driver: pass 1 finds a first solution per cube (two-phase, max 22 moves);
// pass 2 keeps searching for shorter solutions under a deterministic node
// budget (nodes counted, never the clock), so two runs are byte-identical.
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
// Shared search state; the node counter is the only budget — never the clock.
const S = { nodes: 0, limit: 0, aborted: false };
const path1 = new Array(24); // phase-1 moves (numbers 0..17)
const path2 = new Array(24); // phase-2 moves (indices into P2)
let foundLen2 = -1;

function lb2Of(cp, eu, es, par) {
  const a = prunCP[cp * 2 + par];
  const b = prunE[eu * 24 + es];
  const c = prunCS[cp * 24 + es];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}

function dfs2(cp, eu, es, par, depth, limit, lastFace) {
  if (S.aborted) return false;
  S.nodes++;
  if (S.nodes > S.limit) { S.aborted = true; return false; }
  if (cp === 0 && eu === 0 && es === 0 && par === 0) { foundLen2 = depth; return true; }
  const lb = lb2Of(cp, eu, es, par);
  if (depth + lb > limit) return false;
  if (depth >= limit) return false;
  for (let i = 0; i < 10; i++) {
    const f = P2_FACE[i];
    if (f === lastFace) continue;
    if (OPP[f] === lastFace && f < lastFace) continue;
    path2[depth] = i;
    if (dfs2(cornerMove10[cp * 10 + i], edgeUDMove10[eu * 10 + i],
      edgeSliceMove10[es * 10 + i], par ^ parityMove10[i], depth + 1, limit, f)) return true;
    if (S.aborted) return false;
  }
  return false;
}

function solvePhase2(cp, eu, es, par, limit) {
  const lb = lb2Of(cp, eu, es, par);
  for (let d = lb; d <= limit; d++) {
    foundLen2 = -1;
    if (dfs2(cp, eu, es, par, 0, d, -1)) return foundLen2;
    if (S.aborted) return -1;
  }
  return -1;
}

// Phase-1 working state (mutated in place; a move and its inverse restore it).
const W = {
  cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12),
  twist: 0, flip: 0, slice: 0,
};
const _cp = new Array(8); const _co = new Array(8);
const _ep = new Array(12); const _eo = new Array(12);

function applyMoveW(m) {
  const mc = MOVE[m];
  for (let i = 0; i < 8; i++) { _cp[i] = W.cp[mc.cp[i]]; _co[i] = (W.co[mc.cp[i]] + mc.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { _ep[i] = W.ep[mc.ep[i]]; _eo[i] = (W.eo[mc.ep[i]] + mc.eo[i]) % 2; }
  for (let i = 0; i < 8; i++) { W.cp[i] = _cp[i]; W.co[i] = _co[i]; }
  for (let i = 0; i < 12; i++) { W.ep[i] = _ep[i]; W.eo[i] = _eo[i]; }
  W.twist = twistMove[W.twist * 18 + m];
  W.flip = flipMove[W.flip * 18 + m];
  W.slice = sliceMove[W.slice * 18 + m];
}

let foundMoves = null; // full solution (move numbers) once found

function dfs1(depth, limit1, totalLimit, lastFace) {
  if (S.aborted) return false;
  S.nodes++;
  if (S.nodes > S.limit) { S.aborted = true; return false; }
  if (W.twist === 0 && W.flip === 0 && W.slice === SOLVED_SLICE) {
    const cp0 = perm8Of(W.cp);
    const eu0 = edgeUDOf(W.ep);
    const es0 = edgeSliceOf(W.ep);
    const par0 = parityOf(W.cp);
    const rem = totalLimit - depth;
    if (rem >= 0) {
      const d2 = solvePhase2(cp0, eu0, es0, par0, rem);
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
  const lb1 = Math.max(prunTS[W.twist * 495 + W.slice], prunFS[W.flip * 495 + W.slice]);
  if (depth + lb1 > limit1) return false;
  if (depth + lb1 > totalLimit) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (OPP[f] === lastFace && f < lastFace) continue;
    path1[depth] = m;
    applyMoveW(m);
    if (dfs1(depth + 1, limit1, totalLimit, f)) return true;
    applyMoveW(invMove(m));
    if (S.aborted) return false;
  }
  return false;
}

// Solve one cube. Returns move numbers, or null when the node budget runs
// out (or no solution exists within the limits). Deterministic.
// Phase-1 depth is deepened from its lower bound upward: small phase-1
// depths have small search trees, so the first solution comes fast.
function solveCube(cube, totalLimit, nodeLimit, maxLimit1) {
  if (isSolvedCubie(cube)) return [];
  for (let i = 0; i < 8; i++) { W.cp[i] = cube.cp[i]; W.co[i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { W.ep[i] = cube.ep[i]; W.eo[i] = cube.eo[i]; }
  W.twist = twistOf(W.co); W.flip = flipOf(W.eo); W.slice = sliceOf(W.ep);
  S.nodes = 0; S.limit = nodeLimit; S.aborted = false;
  foundMoves = null;
  const lb1 = Math.max(prunTS[W.twist * 495 + W.slice], prunFS[W.flip * 495 + W.slice]);
  for (let d1 = lb1; d1 <= maxLimit1; d1++) {
    if (dfs1(0, d1, totalLimit, -1)) return foundMoves;
    if (S.aborted) return null;
  }
  return null;
}

// ------------------------------------------------------------------ driver
// Node budgets (work, never the clock): calibrated on the build machine so
// the whole run lands around 30-40 s of search after table building.
const PASS1_CAP = 2000000;
const PASS1_RETRY_CAP = 10000000;
const TOTAL_BUDGET = 70000000;
const ATTEMPT_CAP = 10000000;
const MAX_TOTAL = 22;
const P1_LIMIT = 13;
const P2_LIMIT = 13; // phase-1 depth cap for improvement attempts

function main() {
  buildMoveTables();
  buildPruneTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const cubes = [];
  for (const id of ids) {
    const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = fromFacelets(text);
    cubes.push({ id, cube });
  }
  const best = new Array(cubes.length).fill(null);
  let used = 0;
  // Pass 1: a first solution for every cube.
  for (let i = 0; i < cubes.length; i++) {
    let sol = solveCube(cubes[i].cube, MAX_TOTAL, PASS1_CAP, P1_LIMIT);
    used += S.nodes;
    if (sol === null) { sol = solveCube(cubes[i].cube, MAX_TOTAL, PASS1_RETRY_CAP, 16); used += S.nodes; }
    if (sol === null) { sol = solveCube(cubes[i].cube, MAX_TOTAL, PASS1_RETRY_CAP, 20); used += S.nodes; }
    best[i] = sol;
  }
  // Pass 2: keep shortening the longest solutions while budget remains.
  const done = new Array(cubes.length).fill(false);
  for (let i = 0; i < cubes.length; i++) if (best[i] === null) done[i] = true;
  while (used < TOTAL_BUDGET) {
    let pick = -1;
    for (let i = 0; i < cubes.length; i++) {
      if (done[i] || best[i] === null) continue;
      if (pick < 0 || best[i].length > best[pick].length) pick = i;
    }
    if (pick < 0) break;
    const cap = Math.min(ATTEMPT_CAP, TOTAL_BUDGET - used);
    const target = best[pick].length - 1;
    if (target < 1) { done[pick] = true; continue; }
    const sol = solveCube(cubes[pick].cube, target, cap, P2_LIMIT);
    used += S.nodes;
    if (sol !== null) {
      best[pick] = sol;
    } else {
      // Aborted (cap out) or proven none: never retry the same (cube,
      // target, cap) — the search is deterministic, so a retry would
      // reproduce the identical aborted search and burn the budget.
      done[pick] = true;
    }
  }
  for (let i = 0; i < cubes.length; i++) {
    mkdirSync(join(O, cubes[i].id), { recursive: true });
    const text = best[i] === null ? '' : best[i].map(moveName).join(' ');
    writeFileSync(join(O, cubes[i].id, 'solution.txt'), text + '\n');
  }
}

main();
