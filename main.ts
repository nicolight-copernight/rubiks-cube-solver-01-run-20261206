// A Kociemba-style two-phase Rubik's Cube solver, written from scratch for the
// make.fun "Build the best Rubik's Cube solver" competition (make.fun/rubiks-
// cube-solver-01-run-20261129).  MIT licensed.
//
// Each cube is a random face-turn scramble of 16..18 moves with no cancelling
// neighbours, so its optimal solution is short (distance ~13..16 in the HTM,
// always <= the scramble length).  This solver therefore searches for SHORT
// solutions, not just any solution.  It implements Herbert Kociemba's two-phase
// algorithm in its own words:
//   * Phase 1 brings the cube into the subgroup G1 (all corners and edges
//     oriented, the four middle-slice edges FR,FL,BL,BR collected into the
//     slice), using all 18 face turns.
//   * Phase 2 solves the remaining corner/slice/UD-edge permutation inside G1,
//     using the generators of G1 (U,D,R,L any turn, plus F2,B2).
// Move tables and pruning tables are generated at startup from the cube
// definitions (nothing large is hardcoded), and the whole search is a
// deterministic iterative-deepening search budgeted by NODE COUNT, never by the
// wall clock, so two runs emit byte-identical outputs.
//
// Interface (the kit's checker): the program reads /input/<id>/cube.txt, a
// 54-letter facelet string in Kociemba's order (faces U,R,F,D,L,B, 9 facelets
// each), and writes /output/<id>/solution.txt as moves separated by spaces,
// each a face letter U/R/F/D/L/B optional '2' or "'".  Move number m = face*3+
// power (face in U,R,F,D,L,B, power 0 quarter, 1 half, 2 counter).  The solved
// cube is UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB.
//
// The single face-turn tables below are the checker's cubie model (the shared
// spec, generator/subject/cube.mjs and scorer/checker/cube.mjs): for a turn of
// face f, newCorner[c] = old[cp[f][c]] with orientation +co[f][c]; likewise for
// edges.  Corner slots 0..7 = URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edge slots 0..11
// = UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR (the slice edges are slots 8..11).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// Face-turn tables: for face f, new[c] = old[p[f][c]] (+ o orientation).
const cpT = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6]];
const coT = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1]];
const epT = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7]];
const eoT = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]];

// Composite per-move-number tables.  A "corner op" (p,o) means new[c]=old[p[c]]+o[c].
function compose(pA, oA, pB, oB) { // apply opB after opA
  const n = pA.length, p = new Array(n), o = new Array(n);
  for (let i = 0; i < n; i++) { p[i] = pA[pB[i]]; o[i] = oA[pB[i]] + oB[i]; }
  return [p, o];
}
const FCp = [], FCo = [], FEp = [], FEo = [];
(function buildMoves() {
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0, r = m % 3;
    let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
    let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let k = 0; k <= r; k++) {
      [cp, co] = compose(cp, co, cpT[f], coT[f]); for (let i = 0; i < 8; i++) co[i] %= 3;
      [ep, eo] = compose(ep, eo, epT[f], eoT[f]); for (let i = 0; i < 12; i++) eo[i] &= 1;
    }
    FCp.push(cp); FCo.push(co); FEp.push(ep); FEo.push(eo);
  }
})();

// ---- combinatorics ----
const FAC = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permRank(a) {
  let r = 0, n = a.length;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++; r += c * FAC[n - 1 - i]; }
  return r;
}
function permUnrank(r, n) {
  const used = new Uint8Array(n), a = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FAC[n - 1 - i]; let k = (r / f) | 0; r -= k * f;
    let c = 0; while (used[c]) c++; while (k > 0) { c++; while (used[c]) c++; k--; }
    used[c] = 1; a[i] = c;
  }
  return a;
}
function binom(n, k) { if (n < k) return 0; let r = 1; for (let i = 0; i < k; i++) r = (r * (n - i) / (i + 1)) | 0; return r; }
function combRank(s) { // colex rank of a 4-subset of 0..11 (0..494)
  let r = 0; for (let i = 0; i < 4; i++) r += binom(s[i], i + 1); return r;
}
function combUnrank(r) { // inverse of combRank (colex)
  const s = new Array(4); for (let i = 3; i >= 0; i--) {
    let k = i; while (k < 12 && binom(k + 1, i + 1) <= r) k++;
    r -= binom(k, i + 1); s[i] = k;
  }
  return s.sort((a, b) => a - b);
}
const SLICE_SOLVED = combRank([8, 9, 10, 11]);

// ---- phase-1 coordinates (slot indexed, closed under moves) ----
const NT = 2187, NF = 2048, NS = 495;
function twistOf(co) { let x = 0, p = 1; for (let i = 0; i < 7; i++) { x += co[i] * p; p *= 3; } return x; }
function flipOf(eo) { let x = 0; for (let i = 0; i < 11; i++) if (eo[i]) x |= (1 << i); return x; }
function sliceOf(ep) { const s = []; for (let p = 0; p < 12; p++) if (ep[p] >= 8) s.push(p); return combRank(s); }
function edgeOf(ep, lo, hi) { const a = new Array(hi - lo); for (let i = lo; i < hi; i++) a[i - lo] = ep[i] - (lo === 8 ? 8 : 0); return a; }

// coordinate "move" tables: twistMove[v*18+m] etc.  We build them by decoding a
// value to a vector, applying the move's slot operation, encoding.
function buildTwistMove() {
  const t = new Int32Array(NT * 18), v = new Int32Array(8), n = new Int32Array(8);
  for (let val = 0; val < NT; val++) {
    let x = val; for (let i = 0; i < 7; i++) { v[i] = x % 3; x = (x / 3) | 0; }
    let s = 0; for (let i = 0; i < 7; i++) s += v[i]; v[7] = (3 - s % 3) % 3;
    for (let m = 0; m < 18; m++) {
      const p = FCp[m], o = FCo[m];
      for (let c = 0; c < 8; c++) n[c] = (v[p[c]] + o[c]) % 3;
      let z = 0, pw = 1; for (let i = 0; i < 7; i++) { z += n[i] * pw; pw *= 3; } t[val * 18 + m] = z;
    }
  }
  return t;
}
function buildFlipMove() {
  const t = new Int32Array(NF * 18), v = new Int32Array(12), n = new Int32Array(12);
  for (let val = 0; val < NF; val++) {
    let x = val; for (let i = 0; i < 11; i++) { v[i] = x & 1; x >>= 1; }
    let s = 0; for (let i = 0; i < 11; i++) s += v[i]; v[11] = s & 1;
    for (let m = 0; m < 18; m++) {
      const p = FEp[m], o = FEo[m];
      for (let e = 0; e < 12; e++) n[e] = (v[p[e]] + o[e]) & 1;
      let z = 0; for (let i = 0; i < 11; i++) if (n[i]) z |= (1 << i); t[val * 18 + m] = z;
    }
  }
  return t;
}
function buildSliceMove() {
  const t = new Int32Array(NS * 18), inv = new Int32Array(12), set = new Array(4), ns = new Array(4);
  for (let val = 0; val < NS; val++) {
    const u = combUnrank(val);
    for (let i = 0; i < 4; i++) set[i] = u[i];
    for (let m = 0; m < 18; m++) {
      const p = FEp[m]; for (let e = 0; e < 12; e++) inv[p[e]] = e;
      for (let i = 0; i < 4; i++) ns[i] = inv[set[i]];
      t[val * 18 + m] = combRank(ns.slice().sort((a, b) => a - b));
    }
  }
  return t;
}
function buildPermMove(n) { // corner-permutation coordinate move table (n=corners, FAC[n] values)
  const cap = FAC[n], t = new Int32Array(cap * 18), a = new Array(n), b = new Array(n);
  for (let val = 0; val < cap; val++) {
    const u = permUnrank(val, n); for (let i = 0; i < n; i++) a[i] = u[i];
    for (let m = 0; m < 18; m++) {
      const p = FCp[m]; for (let i = 0; i < n; i++) b[i] = a[p[i]]; t[val * 18 + m] = permRank(b);
    }
  }
  return t;
}
const twistMove = buildTwistMove();
const flipMove = buildFlipMove();
const sliceMove = buildSliceMove();
const cpMove = buildPermMove(8); // corners
const ALL18 = new Array(18); for (let i = 0; i < 18; i++) ALL18[i] = i;

// UD-edge permutation move table (slots 0..7) and slice-permutation move table (slots 8..11).
function buildEdMove(lo, hi) {
  const n = hi - lo, cap = FAC[n], t = new Int32Array(cap * 18), a = new Array(n), b = new Array(n);
  for (let val = 0; val < cap; val++) {
    const u = permUnrank(val, n); for (let i = 0; i < n; i++) a[i] = u[i];
    for (let m = 0; m < 18; m++) {
      const p = FEp[m]; for (let i = 0; i < n; i++) b[i] = a[p[lo + i] - lo]; t[val * 18 + m] = permRank(b);
    }
  }
  return t;
}
const udMove = buildEdMove(0, 8); // 8! 
const mpMove = buildEdMove(8, 12); // 4!

// ---- pruning tables by BFS ----
function makePrune(nA, nB, tA, tB, moves, ta, tb) {
  const size = nA * nB, d = new Uint8Array(size), q = new Int32Array(size);
  d.fill(255);
  const start = ta * nB + tb; d[start] = 0; q[0] = start; let head = 0, tail = 1;
  while (head < tail) {
    const id = q[head++], a = (id / nB) | 0, b = id % nB, di = d[id];
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k], nid = tA[a * 18 + m] * nB + tB[b * 18 + m];
      if (d[nid] === 255) { d[nid] = di + 1; q[tail++] = nid; }
    }
  }
  return d;
}
const P1A = makePrune(NT, NS, twistMove, sliceMove, ALL18, 0, SLICE_SOLVED);
const P1B = makePrune(NF, NS, flipMove, sliceMove, ALL18, 0, SLICE_SOLVED);
const P2MOV = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U,U2,U',D,D2,D',R2,F2,L2,B2
const P2CM = makePrune(40320, 24, cpMove, mpMove, P2MOV, 0, 0);
const P2PM = makePrune(40320, 24, udMove, mpMove, P2MOV, 0, 0);

// ---- facelet <-> cubie ----
const CF = [
  [37, 19, 20], [34, 27, 12], [28, 30, 51], [31, 45, 19],
  [15, 26, 21], [10, 36, 25], [7, 49, 39], [16, 46, 43]]; // facelet idx of corners (computed)
const EF = [
  [33, 20], [35, 26], [31, 37], [29, 46], [42, 17], [38, 25], [40, 35], [44, 43],
  [24, 21], [22, 33], [48, 36], [46, 19]];                  // facelet idx of edges
const COR_COL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDG_COL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
(function initFL() {
  const cell = (face, n) => 9 * 'URFDLB'.indexOf(face) + n - 1;
  const cfl = [
    [cell('U', 9), cell('R', 1), cell('F', 3)], [cell('U', 7), cell('F', 1), cell('L', 3)],
    [cell('U', 1), cell('L', 1), cell('B', 3)], [cell('U', 3), cell('B', 1), cell('R', 3)],
    [cell('D', 3), cell('F', 9), cell('R', 7)], [cell('D', 1), cell('L', 9), cell('F', 7)],
    [cell('D', 7), cell('B', 9), cell('L', 7)], [cell('D', 9), cell('R', 9), cell('B', 7)]];
  const efl = [
    [cell('U', 6), cell('R', 2)], [cell('U', 8), cell('F', 2)], [cell('U', 4), cell('L', 2)],
    [cell('U', 2), cell('B', 2)], [cell('D', 6), cell('R', 8)], [cell('D', 2), cell('F', 8)],
    [cell('D', 4), cell('L', 8)], [cell('D', 8), cell('B', 8)], [cell('F', 6), cell('R', 4)],
    [cell('F', 4), cell('L', 6)], [cell('B', 6), cell('L', 4)], [cell('B', 4), cell('R', 6)]];
  for (let i = 0; i < 8; i++) for (let k = 0; k < 3; k++) CF[i][k] = cfl[i][k];
  for (let i = 0; i < 12; i++) for (let k = 0; k < 2; k++) EF[i][k] = efl[i][k];
})();
function parseCube(s) {
  const cp = new Int32Array(8), co = new Int32Array(8), ep = new Int32Array(12), eo = new Int32Array(12);
  const seenC = new Array(8).fill(false), seenE = new Array(12).fill(false);
  for (let i = 0; i < 8; i++) {
    const f0 = CF[i]; let ori = 0;
    while (ori < 3 && s[f0[ori]] !== 'U' && s[f0[ori]] !== 'D') ori++;
    const c0 = s[f0[ori]], c1 = s[f0[(ori + 1) % 3]], c2 = s[f0[(ori + 2) % 3]];
    let j = -1; for (let k = 0; k < 8; k++) if (COR_COL[k][0] === c0 && COR_COL[k][1] === c1 && COR_COL[k][2] === c2) { j = k; break; }
    if (j < 0 || seenC[j]) return null;
    seenC[j] = true; cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) if (EDG_COL[k][0] === a && EDG_COL[k][1] === b) { j = k; break; }
    if (j < 0) { o = 1; for (let k = 0; k < 12; k++) if (EDG_COL[k][0] === b && EDG_COL[k][1] === a) { j = k; break; } }
    if (j < 0 || seenE[j]) return null;
    seenE[j] = true; ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function toFacelets(c) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACES[f];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = COR_COL[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EDG_COL[c.ep[i]][n];
  return out.join('');
}
function applyCube(cp, co, ep, eo, m) { // returns new arrays
  const p = FCp[m], o = FCo[m], pe = FEp[m], oe = FEo[m];
  const ncp = new Int32Array(8), nco = new Int32Array(8);
  for (let i = 0; i < 8; i++) { ncp[i] = cp[p[i]]; nco[i] = (co[p[i]] + o[i]) % 3; }
  const nep = new Int32Array(12), neo = new Int32Array(12);
  for (let i = 0; i < 12; i++) { nep[i] = ep[pe[i]]; neo[i] = (eo[pe[i]] + oe[i]) & 1; }
  return [ncp, nco, nep, neo];
}
function solvedOf(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---- search ----
// Phase-1 state is a flat Uint8Array(40): [cp0..7 | co0..7 | ep0..11 | eo0..11].
// Moves are applied in place and undone with the inverse move, so the DFS
// allocates (almost) nothing and is deterministic.
const IM = new Array(18); // inverse move number
(function buildInv() { const invPow = [2, 1, 0]; for (let m = 0; m < 18; m++) IM[m] = ((m / 3) | 0) * 3 + invPow[m % 3]; })();
const _scr = new Uint8Array(40);
function applyInPlace(s, m) {
  const p = FCp[m], o = FCo[m], pe = FEp[m], oe = FEo[m];
  for (let i = 0; i < 8; i++) { _scr[i] = s[p[i]]; _scr[8 + i] = (s[8 + p[i]] + o[i]) % 3; }
  for (let i = 0; i < 12; i++) { _scr[16 + i] = s[16 + pe[i]]; _scr[28 + i] = (s[28 + pe[i]] + oe[i]) & 1; }
  s.set(_scr);
}
function stateFrom(c) { const s = new Uint8Array(40); s.set(c.cp, 0); s.set(c.co, 8); s.set(c.ep, 16); s.set(c.eo, 28); return s; }
function twistOfState(s) { let x = 0, pw = 1; for (let i = 0; i < 7; i++) { x += s[8 + i] * pw; pw *= 3; } return x; }
function flipOfState(s) { let x = 0; for (let i = 0; i < 11; i++) if (s[28 + i]) x |= (1 << i); return x; }
function sliceOfState(s) { const a = []; for (let p = 0; p < 12; p++) if (s[16 + p] >= 8) a.push(p); return combRank(a); }
function cpRankState(s) { const n = 8; let r = 0; for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (s[j] < s[i]) c++; r += c * FAC[n - 1 - i]; } return r; }
function udRankState(s) { const n = 8; let r = 0; for (let i = 0; i < n; i++) { const v = s[16 + i]; let c = 0; for (let j = i + 1; j < n; j++) if (s[16 + j] < v) c++; r += c * FAC[n - 1 - i]; } return r; }
function mpRankState(s) { const n = 4; let r = 0; for (let i = 0; i < n; i++) { const v = s[24 + i] - 8; let c = 0; for (let j = i + 1; j < n; j++) if (s[24 + j] - 8 < v) c++; r += c * FAC[n - 1 - i]; } return r; }

let BUDGET = 0;
let d2Stack = [];

function phase2Solvable(c, u, m2, maxlen) {      // smallest phase-2 length <= maxlen; records moves in d2Stack
  for (let deep = 0; deep <= maxlen; deep++) {
    d2Stack.length = 0;
    if (d2dfs(c, u, m2, deep, -1, 0)) return true;
  }
  return false;
}
function d2dfs(c, u, m2, rem, lastFace, _  ) {
  if (BUDGET <= 0) return false;
  BUDGET--;
  if (rem === 0) return c === 0 && u === 0 && m2 === 0;
  if (Math.max(P2CM[c * 24 + m2], P2PM[u * 24 + m2]) > rem) return false;
  for (let k = 0; k < P2MOV.length; k++) {
    const m = P2MOV[k];
    if (((m / 3) | 0) === lastFace) continue;
    if (BUDGET <= 0) return false;
    const cc = cpMove[c * 18 + m], uu = udMove[u * 18 + m], mm = mpMove[m2 * 18 + m];
    d2Stack.push(m);
    if (d2dfs(cc, uu, mm, rem - 1, (m / 3) | 0, 0)) return true;
    d2Stack.pop();
  }
  return false;
}

// Phase-1 DFS to depth `limit`.  At every G1 node it tries to finish in phase 2
// within a total of `tot` moves; a solution is found when depth + phase2 <= tot.
// Returns true and leaves phase-2 moves in d2Stack when a full solution exists.
function phase1dfs(s, depth, limit, tot, prefix) {
  if (BUDGET <= 0) return false;
  BUDGET--;
  const twist = twistOfState(s), flip = flipOfState(s), sl = sliceOfState(s);
  if (twist === 0 && flip === 0 && sl === SLICE_SOLVED) {
    if (depth <= tot && phase2Solvable(cpRankState(s), udRankState(s), mpRankState(s), tot - depth)) return true;
    // else fall through: keep looking at deeper phase-1 splits
  }
  const p1 = Math.max(P1A[twist * NS + sl], P1B[flip * NS + sl]);
  if (depth + p1 > limit) return false;
  if (depth >= limit) return false;
  const lastFace = depth > 0 ? ((prefix[depth - 1] / 3) | 0) : -1;
  for (let m = 0; m < 18; m++) {
    if (BUDGET <= 0) return false;
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    applyInPlace(s, m);
    prefix.push(m);
    if (phase1dfs(s, depth + 1, limit, tot, prefix)) return true;
    prefix.pop();
    applyInPlace(s, IM[m]);
  }
  return false;
}

// Phase-1 move ordering: try the six useful half-turns first (fastest way to
// improve the G1 coordinates), then counters, then quarters.  Deterministic.
const P1ORDER = [1, 4, 7, 10, 13, 16, 2, 5, 11, 14, 17, 0, 3, 6, 9, 12, 15];

// ---- Phase-1 search (in-place cubie arrays) ----
// Phase-1 tracks the full cube arrays.  The phase-2 coordinates cp/ud/mp are
// position-based permutation ranks and are only valid once the cube is inside
// G1 (all edges back in their own slices), so they are recomputed from the
// arrays at a G1 node rather than tracked through the search.
let BFL = 99, BSOL = null, SPLITD = 0, SPLIT2 = 0;   // best total length / best solution / phase1 & phase2 split
// Find a phase-1 sequence of exactly `d1` moves ending in G1 whose phase-2
// completion beats the current best total; returns true and stops the current
// d1 on the first such completion.
function phase1Imp(s0, d1, prefix) {
  const s = new Uint8Array(s0);
  return phase1ImpDfs(s, 0, d1, prefix);
}
function phase1ImpDfs(s, depth, d1, prefix) {
  if (BUDGET <= 0) return true;              // budget exhausted: bail out of this d1
  BUDGET--;
  const twist = twistOfState(s), flip = flipOfState(s), sl = sliceOfState(s);
  if (depth === d1) {
    if (twist === 0 && flip === 0 && sl === SLICE_SOLVED) {
      const cpr = cpRankState(s), udr = udRankState(s), mpr = mpRankState(s);
      // Phase-2 lower bound from the pruning tables: skip the costly IDA when
      // this G1 cube provably cannot beat the current best total.
      const p2lo = Math.max(P2CM[cpr * 24 + mpr], P2PM[udr * 24 + mpr]);
      if (depth + p2lo < BFL) {
        const maxPh2 = BFL - 1 - depth;
        if (maxPh2 >= 0 && phase2Solvable(cpr, udr, mpr, maxPh2)) {
          const total = depth + d2Stack.length;
          if (total < BFL) { BFL = total; BSOL = prefix.concat(d2Stack); SPLITD = depth; SPLIT2 = d2Stack.length; }
          return true;
        }
      }
    }
    return false;
  }
  const p1 = Math.max(P1A[twist * NS + sl], P1B[flip * NS + sl]);
  if (depth + p1 > d1) return false;
  if (depth >= d1) return false;
  const lastFace = depth > 0 ? ((prefix[depth - 1] / 3) | 0) : -1;
  for (let k = 0; k < P1ORDER.length; k++) {
    if (BUDGET <= 0) return true;
    const m = P1ORDER[k];
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    applyInPlace(s, m);
    prefix.push(m);
    if (phase1ImpDfs(s, depth + 1, d1, prefix)) { prefix.pop(); applyInPlace(s, IM[m]); return true; }
    prefix.pop();
    applyInPlace(s, IM[m]);
  }
  return false;
}

function solveCube(fs) {
  const cube = parseCube(fs);
  if (cube === null) return null;
  if (toFacelets(cube) !== fs.trim()) return null;
  const s = stateFrom(cube);
  const dbg = process.env.MAKEFUN_DEBUG;
  BFL = 99; BSOL = null;
  // IDA on phase-1 length: increasing `d1`, each completion must beat the
  // current best total.  Stop once a phase-1 prefix can no longer help (or the
  // per-cube node budget ends).  A solution of length <= 18 always exists (the
  // inverse of the scramble), so the loop is guaranteed to find one.
  let lastBud = BUDGET;
  for (let d1 = 0; d1 < BFL && BUDGET > 0; d1++) {
    const prefix = [];
    d2Stack.length = 0;
    phase1Imp(s, d1, prefix);
    if (dbg) console.error(`  d1=${d1} best=${BFL===99?'-':BFL} spent=${(lastBud - BUDGET).toLocaleString()} ${BSOL?('solLen='+BSOL.length+' split='+SPLITD+'+'+SPLIT2):''}`);
    lastBud = BUDGET;
  }
  return BSOL;
}
function solveWithBudget(fs, budget) {
  BUDGET = budget;
  return solveCube(fs);
}
function setBudget(b) { BUDGET = b; }

function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }

// ---- entry point ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// One node budget shared over the whole set (deterministic), split evenly.
const NODE_BUDGET = process.env.MAKEFUN_NODE_BUDGET ? +process.env.MAKEFUN_NODE_BUDGET : 96000000;

function main() {
  const ids = readdirSync(I).sort();
  const per = Math.max(1, (NODE_BUDGET / ids.length) | 0); // fair, deterministic share
  for (const id of ids) {
    BUDGET = per;
    const fs = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const sol = solveCube(fs);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (sol ? sol.map(moveName).join(' ') : '') + '\n');
  }
}
export { solveCube, solveWithBudget, setBudget, moveName, parseCube, applyCube, solvedOf, toFacelets, BUDGET, NODE_BUDGET,
  twistOf, flipOf, sliceOf, P1A, P1B, P2CM, P2PM, SLICE_SOLVED, combRank, combUnrank, binom, NS,
  cpMove, udMove, mpMove, P2MOV, FCp, FCo, FEp, FEo, twistMove, flipMove, sliceMove,
  applyInPlace, IM, stateFrom, cpRankState, udRankState, mpRankState, twistOfState, flipOfState, sliceOfState,
  phase2Solvable, d2Stack };
if (typeof process !== 'undefined' && process.argv && process.argv[1] && /main\.ts$/.test(process.argv[1])) main();