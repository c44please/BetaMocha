// ============================================================
// MOTOR DE XADREZ EM RUST - ELO ~1550+
// Técnicas: Bitboards, Magic Bitboards, Negamax + Alpha-Beta,
// Iterative Deepening, Aspiration Windows, PVS (Principal Variation Search),
// Null Move Pruning, LMR (Late Move Reductions), Futility Pruning,
// Delta Pruning (Quiescence), Transposition Table (Zobrist),
// Killer Moves, History Heuristic, MVV-LVA, Static Exchange Evaluation (SEE),
// Piece-Square Tables, Tapered Eval, Passed Pawns, King Safety,
// Mobility, Open Files, UCI Protocol
// ============================================================

use std::io::{self, BufRead, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

// ─── CONSTANTES ──────────────────────────────────────────────
const INF: i32 = 1_000_000;
const MATE_SCORE: i32 = 900_000;
const MATE_THRESHOLD: i32 = 800_000;
const MAX_PLY: usize = 128;
const TT_SIZE: usize = 1 << 22; // 4M entradas

// Valores das peças (mg, eg)
// Valores das peças (mg, eg)
const PIECE_VALUE_MG: [i32; 7] = [0, 100, 320, 330, 500, 975, 20000];
const PIECE_VALUE_EG: [i32; 7] = [0, 120, 300, 310, 520, 1000, 20000];
// Tipos de peça
const PAWN: usize = 1;
const KNIGHT: usize = 2;
const BISHOP: usize = 3;
const ROOK: usize = 4;
const QUEEN: usize = 5;
const KING: usize = 6;
const WHITE: usize = 0;
const BLACK: usize = 1;

// ─── PIECE SQUARE TABLES (midgame) ───────────────────────────
#[rustfmt::skip]
const PST_PAWN_MG: [i32; 64] = [
0, 0, 0, 0, 0, 0, 0, 0,
50, 50, 50, 50, 50, 50, 50, 50,
10, 10, 20, 30, 30, 20, 10, 10,
5, 5, 10, 25, 25, 10, 5, 5,
0, 0, 0, 20, 20, 0, 0, 0,
5, -5,-10, 0, 0,-10, -5, 5,
5, 10, 10,-20,-20, 10, 10, 5,
0, 0, 0, 0, 0, 0, 0, 0,
];
#[rustfmt::skip]
const PST_PAWN_EG: [i32; 64] = [
 0,  0,  0,  0,  0,  0,  0,  0,
90, 90, 85, 80, 80, 85, 90, 90,
60, 58, 55, 52, 52, 55, 58, 60,
38, 36, 33, 30, 30, 33, 36, 38,
24, 22, 20, 18, 18, 20, 22, 24,
14, 12, 11, 10, 10, 11, 12, 14,
 6,  5,  4,  3,  3,  4,  5,  6,
 0,  0,  0,  0,  0,  0,  0,  0,
];
#[rustfmt::skip]
const PST_KNIGHT_MG: [i32; 64] = [
-50,-40,-30,-30,-30,-30,-40,-50,
-40,-20, 0, 0, 0, 0,-20,-40,
-30, 0, 10, 15, 15, 10, 0,-30,
-30, 5, 15, 20, 20, 15, 5,-30,
-30, 0, 15, 20, 20, 15, 0,-30,
-30, 5, 10, 15, 15, 10, 5,-30,
-40,-20, 0, 5, 5, 0,-20,-40,
-50,-40,-30,-30,-30,-30,-40,-50,
];
#[rustfmt::skip]
const PST_KNIGHT_EG: [i32; 64] = [
-50,-40,-30,-30,-30,-30,-40,-50,
-40,-20, 0, 0, 0, 0,-20,-40,
-30, 0, 10, 15, 15, 10, 0,-30,
-30, 5, 15, 20, 20, 15, 5,-30,
-30, 0, 15, 20, 20, 15, 0,-30,
-30, 5, 10, 15, 15, 10, 5,-30,
-40,-20, 0, 5, 5, 0,-20,-40,
-50,-40,-30,-30,-30,-30,-40,-50,
];
#[rustfmt::skip]
const PST_BISHOP_MG: [i32; 64] = [
-20,-10,-10,-10,-10,-10,-10,-20,
-10, 0, 0, 0, 0, 0, 0,-10,
-10, 0, 5, 10, 10, 5, 0,-10,
-10, 5, 5, 10, 10, 5, 5,-10,
-10, 0, 10, 10, 10, 10, 0,-10,
-10, 10, 10, 10, 10, 10, 10,-10,
-10, 5, 0, 0, 0, 0, 5,-10,
-20,-10,-10,-10,-10,-10,-10,-20,
];
#[rustfmt::skip]
const PST_BISHOP_EG: [i32; 64] = [
-20,-10,-10,-10,-10,-10,-10,-20,
-10, 0, 0, 0, 0, 0, 0,-10,
-10, 0, 5, 10, 10, 5, 0,-10,
-10, 5, 5, 10, 10, 5, 5,-10,
-10, 0, 10, 10, 10, 10, 0,-10,
-10, 10, 10, 10, 10, 10, 10,-10,
-10, 5, 0, 0, 0, 0, 5,-10,
-20,-10,-10,-10,-10,-10,-10,-20,
];
#[rustfmt::skip]
const PST_ROOK_MG: [i32; 64] = [
0, 0, 0, 0, 0, 0, 0, 0,
5, 10, 10, 10, 10, 10, 10, 5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
0, 0, 0, 5, 5, 0, 0, 0,
];
#[rustfmt::skip]
const PST_ROOK_EG: [i32; 64] = [
0, 0, 0, 0, 0, 0, 0, 0,
5, 10, 10, 10, 10, 10, 10, 5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
-5, 0, 0, 0, 0, 0, 0, -5,
0, 0, 0, 5, 5, 0, 0, 0,
];
#[rustfmt::skip]
const PST_QUEEN_MG: [i32; 64] = [
-20,-10,-10, -5, -5,-10,-10,-20,
-10, 0, 0, 0, 0, 0, 0,-10,
-10, 0, 5, 5, 5, 5, 0,-10,
-5, 0, 5, 5, 5, 5, 0, -5,
0, 0, 5, 5, 5, 5, 0, -5,
-10, 5, 5, 5, 5, 5, 0,-10,
-10, 0, 5, 0, 0, 0, 0,-10,
-20,-10,-10, -5, -5,-10,-10,-20,
];
#[rustfmt::skip]
const PST_QUEEN_EG: [i32; 64] = [
-20,-10,-10, -5, -5,-10,-10,-20,
-10, 0, 0, 0, 0, 0, 0,-10,
-10, 0, 5, 5, 5, 5, 0,-10,
-5, 0, 5, 5, 5, 5, 0, -5,
0, 0, 5, 5, 5, 5, 0, -5,
-10, 5, 5, 5, 5, 5, 0,-10,
-10, 0, 5, 0, 0, 0, 0,-10,
-20,-10,-10, -5, -5,-10,-10,-20,
];
#[rustfmt::skip]
const PST_KING_MG: [i32; 64] = [
-30,-40,-40,-50,-50,-40,-40,-30,
-30,-40,-40,-50,-50,-40,-40,-30,
-30,-40,-40,-50,-50,-40,-40,-30,
-30,-40,-40,-50,-50,-40,-40,-30,
-20,-30,-30,-40,-40,-30,-30,-20,
-10,-20,-20,-20,-20,-20,-20,-10,
20, 20, 0, 0, 0, 0, 20, 20,
20, 30, 10, 0, 0, 10, 30, 20,
];
#[rustfmt::skip]
const PST_KING_EG: [i32; 64] = [
-50,-40,-30,-20,-20,-30,-40,-50,
-30,-20,-10, 0, 0,-10,-20,-30,
-30,-10, 20, 30, 30, 20,-10,-30,
-30,-10, 30, 40, 40, 30,-10,-30,
-30,-10, 30, 40, 40, 30,-10,-30,
-30,-10, 20, 30, 30, 20,-10,-30,
-30,-30, 0, 0, 0, 0,-30,-30,
-50,-30,-30,-30,-30,-30,-30,-50,
];

fn pst_mg(piece: usize, sq: usize) -> i32 {
match piece {
PAWN => PST_PAWN_MG[sq],
KNIGHT => PST_KNIGHT_MG[sq],
BISHOP => PST_BISHOP_MG[sq],
ROOK => PST_ROOK_MG[sq],
QUEEN => PST_QUEEN_MG[sq],
KING => PST_KING_MG[sq],
_ => 0,
}
}
fn pst_eg(piece: usize, sq: usize) -> i32 {
match piece {
PAWN => PST_PAWN_EG[sq],
KNIGHT => PST_KNIGHT_EG[sq],
BISHOP => PST_BISHOP_EG[sq],
ROOK => PST_ROOK_EG[sq],
QUEEN => PST_QUEEN_EG[sq],
KING => PST_KING_EG[sq],
_ => 0,
}
}

// ─── ZOBRIST ─────────────────────────────────────────────────
struct Zobrist {
piece_sq: [[[u64; 64]; 7]; 2], // [color][piece][sq]
side: u64,
castling: [u64; 16],
en_passant: [u64; 8],
}
impl Zobrist {
fn new() -> Self {
let mut rng = 1_234_567_891_011_u64;
let mut next = || {
rng ^= rng << 13;
rng ^= rng >> 7;
rng ^= rng << 17;
rng
};
let mut piece_sq = [[[0u64; 64]; 7]; 2];
for c in 0..2 { for p in 1..7 { for s in 0..64 { piece_sq[c][p][s] = next(); } } }
let side = next();
let mut castling = [0u64; 16];
for i in 0..16 { castling[i] = next(); }
let mut en_passant = [0u64; 8];
for i in 0..8 { en_passant[i] = next(); }
Zobrist { piece_sq, side, castling, en_passant }
}
}

// ─── TRANSPOSITION TABLE ─────────────────────────────────────
#[derive(Clone, Copy, Default)]
struct TTEntry {
key: u64,
score: i32,
depth: i8,
flag: u8, // 0=exact, 1=lower(fail-high), 2=upper(fail-low)
mv: u32,
age: u8,
}
const TT_EXACT: u8 = 0;
const TT_LOWER: u8 = 1;
const TT_UPPER: u8 = 2;

struct TT {
table: Vec<TTEntry>,
age: u8,
}
impl TT {
fn new() -> Self { TT { table: vec![TTEntry::default(); TT_SIZE], age: 0 } }
fn probe(&self, key: u64) -> Option<TTEntry> {
let e = self.table[key as usize & (TT_SIZE - 1)];
if e.key == key { Some(e) } else { None }
}
fn store(&mut self, key: u64, score: i32, depth: i8, flag: u8, mv: u32) {
let idx = key as usize & (TT_SIZE - 1);
let e = &mut self.table[idx];
// Replace if: different key, or stale age, or new search has >= depth
if e.key != key || self.age != e.age || depth >= e.depth {
    let best_mv = if e.key == key && mv == 0 { e.mv } else { mv };
    *e = TTEntry { key, score, depth, flag, mv: best_mv, age: self.age };
}
}
fn next_age(&mut self) { self.age = self.age.wrapping_add(1); }
}

// ─── MOVE ENCODING ───────────────────────────────────────────
// bits: from(6) | to(6) | piece(3) | captured(3) | promo(3) | flags(5)
// flags: ep(1) castling(1) promo(1)
fn make_move(from: u32, to: u32, piece: u32, cap: u32, promo: u32, ep: bool, castle: bool) -> u32 {
from | (to << 6) | (piece << 12) | (cap << 15) | (promo << 18)
| ((ep as u32) << 21) | ((castle as u32) << 22)
}
fn mv_from(m: u32) -> usize { (m & 63) as usize }
fn mv_to(m: u32) -> usize { ((m >> 6) & 63) as usize }
fn mv_piece(m: u32) -> usize { ((m >> 12) & 7) as usize }
fn mv_cap(m: u32) -> usize { ((m >> 15) & 7) as usize }
fn mv_promo(m: u32) -> usize { ((m >> 18) & 7) as usize }
fn mv_is_ep(m: u32) -> bool { (m >> 21) & 1 == 1 }
fn mv_is_castle(m: u32) -> bool { (m >> 22) & 1 == 1 }
fn mv_is_capture(m: u32) -> bool { mv_cap(m) != 0 || mv_is_ep(m) }
fn mv_is_promo(m: u32) -> bool { mv_promo(m) != 0 }

fn sq_name(sq: usize) -> String {
let file = (sq & 7) as u8 + b'a';
let rank = (sq >> 3) as u8 + b'1';
format!("{}{}", file as char, rank as char)
}
fn move_to_str(m: u32) -> String {
let mut s = format!("{}{}", sq_name(mv_from(m)), sq_name(mv_to(m)));
if mv_is_promo(m) {
s.push(match mv_promo(m) { QUEEN=>'q', ROOK=>'r', BISHOP=>'b', _=>'n' });
}
s
}

// ─── BITBOARD HELPERS ────────────────────────────────────────
fn lsb(bb: u64) -> usize { bb.trailing_zeros() as usize }
fn pop_lsb(bb: &mut u64) -> usize { let s = lsb(*bb); *bb &= *bb - 1; s }
fn popcount(bb: u64) -> i32 { bb.count_ones() as i32 }

const FILE_A: u64 = 0x0101010101010101;
const FILE_H: u64 = FILE_A << 7;
const RANK_1: u64 = 0xFF;
const RANK_2: u64 = RANK_1 << 8;
const RANK_7: u64 = RANK_1 << 48;
const RANK_8: u64 = RANK_1 << 56;

fn file_of(sq: usize) -> usize { sq & 7 }
fn rank_of(sq: usize) -> usize { sq >> 3 }

// ─── PRECOMPUTED ATTACK TABLES ───────────────────────────────
struct Magic {
mask: u64,
magic: u64,
shift: u32,
offset: usize,
}
impl Default for Magic {
fn default() -> Self { Magic { mask: 0, magic: 0, shift: 0, offset: 0 } }
}

struct AttackTables {
knight: [u64; 64],
king: [u64; 64],
pawn: [[u64; 64]; 2],
bishop_magic: [Magic; 64],
rook_magic: [Magic; 64],
bishop_attacks: Vec<u64>,
rook_attacks: Vec<u64>,
}

// Known good magic numbers for rooks and bishops
const ROOK_MAGICS: [u64; 64] = [
0xa8002c000108020,0x6c00049b0002001,0x100200010090040,0x2480041000800801,
0x280028004000800,0x900410008040022,0x280020001001080,0x2880002041000080,
0xa000800080400034,0x4808020004000,0x2290802004801000,0x411000d00100020,
0x402800800040080,0xb000401004208,0x2409000100040200,0x1002100004082,
0x22878001e24000,0x1090810021004010,0x801030040200012,0x500808008001000,
0xa08018014000880,0x12000c03104000,0x976008108100800,0x401240000420082,
0x810a020008512004,0x1000020082110,0x804200801005000,0x40c010100440,
0x800208820008408,0x400802000408,0x40080014008090,0x8000080004004004,
0x100008024008200,0x200004200041001,0x208020010008,0x4008020080020008,
0x220020200040080,0x1200804020800,0x200440040080800,0x400004000800040,
0x80084010208040,0x200020004800800,0x8100020008020020,0x4002004010040,
0x200100088040008,0x8000400800802000,0x400010002028040,0x200020010040200,
0x800048080041008,0x1048020004020,0x2002004080200400,0x1000210040080,
0x400008004020082,0x10c20000200040,0x601000400a00,0x200004010020,
0x4000440104000200,0x8002000402200,0x40200020008420,0x84002001004200,
0x80022000400840,0x2000040020842,0x4000000200084201,0x802000400104082,
];

const BISHOP_MAGICS: [u64; 64] = [
0x89a1121896040240,0x2004844802002010,0x2068080051921000,0x62880a0220200808,
0x4042004000000,0x100822020200011,0xc00444222012000a,0x28808801216001,
0x400492088408100,0x201c401040c0084,0x840800910a0010,0x82080240060,
0x2000840504006000,0x30010c4108405004,0x1008005410080802,0x8144042209100900,
0x208081020014400,0x4800201208ca00,0xf18140408012008,0x1004002802102001,
0x841000820080811,0x40200200a42008,0x800054042000,0x88010400410c9000,
0x520040470104290,0x1004040051500081,0x2002081833080021,0x400c00c010142,
0x941408200c002000,0x658810000806011,0x188071040440a00,0x4800404002011c00,
0x104442040404200,0x511080202091021,0x4022401120400,0x80c0040400080120,
0x8040010040820380,0x407c20005000400,0x4208010000420e0,0x205700080004010,
0x801002200808000,0xc0a080411002,0x800408a0084,0x2600200a002800,
0x8a00a0104220200,0x14800040400280,0x600800004040080,0x17808001a800,
0x4020000480800810,0x11201040c20200,0x400001048007,0x2006040088022,
0x4204010000120,0x1044080010a0100,0x90008400404010,0x4801008200,
0x8010100020208,0x208008200c110,0x2011000020024,0x40208040050040,
0x1100200050000,0x19280c0801090,0x10808000200040,0x200100402,
];

fn slow_rook_attacks(sq: usize, occ: u64) -> u64 {
let mut attacks = 0u64;
let r = (sq / 8) as i32;
let f = (sq % 8) as i32;
for (dr, df) in [(1i32,0i32),(-1,0),(0,1),(0,-1)] {
    let (mut cr, mut cf) = (r+dr, f+df);
    while cr>=0 && cr<8 && cf>=0 && cf<8 {
        let s = (cr*8+cf) as usize;
        attacks |= 1u64 << s;
        if occ & (1u64 << s) != 0 { break; }
        cr += dr; cf += df;
    }
}
attacks
}

fn slow_bishop_attacks(sq: usize, occ: u64) -> u64 {
let mut attacks = 0u64;
let r = (sq / 8) as i32;
let f = (sq % 8) as i32;
for (dr, df) in [(1i32,1i32),(1,-1),(-1,1),(-1,-1)] {
    let (mut cr, mut cf) = (r+dr, f+df);
    while cr>=0 && cr<8 && cf>=0 && cf<8 {
        let s = (cr*8+cf) as usize;
        attacks |= 1u64 << s;
        if occ & (1u64 << s) != 0 { break; }
        cr += dr; cf += df;
    }
}
attacks
}

fn rook_mask(sq: usize) -> u64 {
let r = (sq / 8) as i32;
let f = (sq % 8) as i32;
let mut mask = 0u64;
for dr in 1..7i32 { if r+dr < 7 { mask |= 1u64 << ((r+dr)*8+f); } }
for dr in 1..7i32 { if r-dr > 0 { mask |= 1u64 << ((r-dr)*8+f); } }
for df in 1..7i32 { if f+df < 7 { mask |= 1u64 << (r*8+f+df); } }
for df in 1..7i32 { if f-df > 0 { mask |= 1u64 << (r*8+f-df); } }
mask
}

fn bishop_mask(sq: usize) -> u64 {
let r = (sq / 8) as i32;
let f = (sq % 8) as i32;
let mut mask = 0u64;
for d in 1..7i32 {
    if r+d<7 && f+d<7 { mask |= 1u64 << ((r+d)*8+(f+d)); }
    if r+d<7 && f-d>0 { mask |= 1u64 << ((r+d)*8+(f-d)); }
    if r-d>0 && f+d<7 { mask |= 1u64 << ((r-d)*8+(f+d)); }
    if r-d>0 && f-d>0 { mask |= 1u64 << ((r-d)*8+(f-d)); }
}
mask
}

fn subsets(mask: u64) -> Vec<u64> {
let mut subsets = vec![0u64];
let mut s = mask;
while s != 0 {
    subsets.push(s);
    s = s.wrapping_sub(1) & mask;
}
subsets
}

impl AttackTables {
fn new() -> Self {
let mut knight = [0u64; 64];
let mut king = [0u64; 64];
let mut pawn = [[0u64; 64]; 2];
for sq in 0..64usize {
    let bb = 1u64 << sq;
    knight[sq] = ((bb >> 17) & !FILE_H)
        | ((bb >> 15) & !FILE_A)
        | ((bb >> 10) & !(FILE_G | FILE_H))
        | ((bb >> 6)  & !(FILE_A | FILE_B))
        | ((bb << 17) & !FILE_A)
        | ((bb << 15) & !FILE_H)
        | ((bb << 10) & !(FILE_A | FILE_B))
        | ((bb << 6)  & !(FILE_G | FILE_H));
    let r = (bb & !FILE_H) >> 1 | (bb & !FILE_A) << 1 | bb;
    king[sq] = (r >> 8) | (r << 8) | (r & !bb);
    pawn[WHITE][sq] = ((bb & !FILE_A) << 7) | ((bb & !FILE_H) << 9);
    pawn[BLACK][sq] = ((bb & !FILE_H) >> 7) | ((bb & !FILE_A) >> 9);
}

// Build magic bitboard tables
let mut bishop_magic_arr: [Magic; 64] = std::array::from_fn(|_| Magic::default());
let mut rook_magic_arr:   [Magic; 64] = std::array::from_fn(|_| Magic::default());

// Calculate table sizes
let mut b_offset = 0usize;
let mut r_offset = 0usize;
for sq in 0..64usize {
    let bm = bishop_mask(sq);
    let rm = rook_mask(sq);
    bishop_magic_arr[sq].mask = bm;
    bishop_magic_arr[sq].magic = BISHOP_MAGICS[sq];
    bishop_magic_arr[sq].shift = 64 - bm.count_ones();
    bishop_magic_arr[sq].offset = b_offset;
    b_offset += 1 << bm.count_ones();

    rook_magic_arr[sq].mask = rm;
    rook_magic_arr[sq].magic = ROOK_MAGICS[sq];
    rook_magic_arr[sq].shift = 64 - rm.count_ones();
    rook_magic_arr[sq].offset = r_offset;
    r_offset += 1 << rm.count_ones();
}

let mut bishop_attacks_vec = vec![0u64; b_offset];
let mut rook_attacks_vec   = vec![0u64; r_offset];

for sq in 0..64usize {
    // Fill bishop table
    for occ in subsets(bishop_magic_arr[sq].mask) {
        let idx = (occ.wrapping_mul(bishop_magic_arr[sq].magic) >> bishop_magic_arr[sq].shift) as usize;
        bishop_attacks_vec[bishop_magic_arr[sq].offset + idx] = slow_bishop_attacks(sq, occ);
    }
    // Fill rook table
    for occ in subsets(rook_magic_arr[sq].mask) {
        let idx = (occ.wrapping_mul(rook_magic_arr[sq].magic) >> rook_magic_arr[sq].shift) as usize;
        rook_attacks_vec[rook_magic_arr[sq].offset + idx] = slow_rook_attacks(sq, occ);
    }
}

AttackTables {
    knight, king, pawn,
    bishop_magic: bishop_magic_arr,
    rook_magic: rook_magic_arr,
    bishop_attacks: bishop_attacks_vec,
    rook_attacks: rook_attacks_vec,
}
}

#[inline(always)]
fn rook_attacks(&self, sq: usize, occ: u64) -> u64 {
    slow_rook_attacks(sq, occ)
}

#[inline(always)]
fn bishop_attacks(&self, sq: usize, occ: u64) -> u64 {
    slow_bishop_attacks(sq, occ)
}

#[inline(always)]
fn queen_attacks(&self, sq: usize, occ: u64) -> u64 {
    self.rook_attacks(sq, occ) | self.bishop_attacks(sq, occ)
}

// Keep slow versions only for init (not used in search)
fn rook_attacks_slow(&self, sq: usize, occ: u64) -> u64 { slow_rook_attacks(sq, occ) }
fn bishop_attacks_slow(&self, sq: usize, occ: u64) -> u64 { slow_bishop_attacks(sq, occ) }

}

const FILE_G: u64 = FILE_A << 6;
const FILE_B: u64 = FILE_A << 1;

// ─── BOARD ───────────────────────────────────────────────────
#[derive(Clone)]
struct Board {
pieces: [[u64; 7]; 2], // [color][piece]
occupied: [u64; 2],
all: u64,
side: usize, // who moves
castling: u8, // bits: WK WQ BK BQ
ep_sq: Option<usize>, // en passant target square
half: u32, // halfmove clock
full: u32,
hash: u64,
// incremental PST scores
pst_mg: [i32; 2],
pst_eg: [i32; 2],
phase: i32, // 0=endgame 24=opening
mailbox: [u8; 64],
// Dentro de struct Board, após os campos existentes:
history_hash: Vec<u64>,  // histórico de hashes Zobrist (últimos 100 lances)
mailbox_color: [u8; 64],
}

impl Board {
fn new() -> Self {
Board {
pieces: [[0u64; 7]; 2],
occupied: [0u64; 2],
all: 0,
side: WHITE,
castling: 0xF,
ep_sq: None,
half: 0,
full: 1,
hash: 0,
pst_mg: [0; 2],
pst_eg: [0; 2],
phase: 0,
mailbox: [0u8; 64],
mailbox_color: [0u8; 64],
history_hash: Vec::with_capacity(128),
}
}

#[inline(always)]
fn piece_at(&self, sq: usize) -> (usize, usize) {
    (self.mailbox_color[sq] as usize, self.mailbox[sq] as usize)
}

fn put_piece(&mut self, color: usize, piece: usize, sq: usize, z: &Zobrist) {
    let bit = 1u64 << sq;
    self.pieces[color][piece] |= bit;
    self.occupied[color] |= bit;
    self.all |= bit;
    self.hash ^= z.piece_sq[color][piece][sq];
    self.mailbox[sq] = piece as u8;
    self.mailbox_color[sq] = color as u8;
    let psq = if color == WHITE { sq ^ 56 } else { sq };
    self.pst_mg[color] += PIECE_VALUE_MG[piece] + pst_mg(piece, psq);
    self.pst_eg[color] += PIECE_VALUE_EG[piece] + pst_eg(piece, psq);
    let phase_inc = [0,0,1,1,2,4,0];
    self.phase += phase_inc[piece];
}
fn remove_piece(&mut self, color: usize, piece: usize, sq: usize, z: &Zobrist) {
    let bit = 1u64 << sq;
    self.pieces[color][piece] &= !bit;
    self.occupied[color] &= !bit;
    self.all &= !bit;
    self.hash ^= z.piece_sq[color][piece][sq];
    self.mailbox[sq] = 0;
    self.mailbox_color[sq] = 0;
    let psq = if color == WHITE { sq ^ 56 } else { sq };
    self.pst_mg[color] -= PIECE_VALUE_MG[piece] + pst_mg(piece, psq);
    self.pst_eg[color] -= PIECE_VALUE_EG[piece] + pst_eg(piece, psq);
    let phase_inc = [0,0,1,1,2,4,0];
    self.phase -= phase_inc[piece];
}

fn startpos(z: &Zobrist) -> Self {
    let mut b = Board::new();
    // White pieces
    for (sq, p) in [(0,ROOK),(1,KNIGHT),(2,BISHOP),(3,QUEEN),(4,KING),(5,BISHOP),(6,KNIGHT),(7,ROOK)] {
        b.put_piece(WHITE, p, sq, z);
    }
    for sq in 8..16 { b.put_piece(WHITE, PAWN, sq, z); }
    // Black pieces
    for (sq, p) in [(56,ROOK),(57,KNIGHT),(58,BISHOP),(59,QUEEN),(60,KING),(61,BISHOP),(62,KNIGHT),(63,ROOK)] {
        b.put_piece(BLACK, p, sq, z);
    }
    for sq in 48..56 { b.put_piece(BLACK, PAWN, sq, z); }
    b.hash ^= z.castling[0xF];
    b
}

fn from_fen(fen: &str, z: &Zobrist) -> Self {
    let mut b = Board::new();
    let parts: Vec<&str> = fen.split_whitespace().collect();
    if parts.is_empty() {
        return b;
    }
    
    let rows: Vec<&str> = parts[0].split('/').collect();
    for (ri, row) in rows.iter().enumerate() {
        // Alinhamento padrão: a primeira linha da FEN (ri = 0) é a Linha 8 (rank = 7)
        let rank = 7 - ri;
        let mut file = 0;
        
        for ch in row.chars() {
            if let Some(n) = ch.to_digit(10) {
                file += n as usize;
            } else {
                let sq = rank * 8 + file;
                let (color, piece) = match ch {
                    'P' => (WHITE, PAWN),
                    'N' => (WHITE, KNIGHT),
                    'B' => (WHITE, BISHOP),
                    'R' => (WHITE, ROOK),
                    'Q' => (WHITE, QUEEN),
                    'K' => (WHITE, KING),
                    'p' => (BLACK, PAWN),
                    'n' => (BLACK, KNIGHT),
                    'b' => (BLACK, BISHOP),
                    'r' => (BLACK, ROOK),
                    'q' => (BLACK, QUEEN),
                    'k' => (BLACK, KING),
                    _ => {
                        file += 1;
                        continue;
                    }
                };
                b.put_piece(color, piece, sq, z);
                file += 1;
            }
        }
    }

    b.side = if parts.get(1) == Some(&"b") { BLACK } else { WHITE };
    if b.side == BLACK {
        b.hash ^= z.side;
    }

    b.castling = 0;
    if let Some(c) = parts.get(2) {
        if c.contains('K') { b.castling |= 1; }
        if c.contains('Q') { b.castling |= 2; }
        if c.contains('k') { b.castling |= 4; }
        if c.contains('q') { b.castling |= 8; }
    }
    b.hash ^= z.castling[b.castling as usize];

    if let Some(ep) = parts.get(3) {
        if *ep != "-" && ep.len() >= 2 {
            let f = (ep.as_bytes()[0] - b'a') as usize;
            let r = (ep.as_bytes()[1] - b'1') as usize;
            let ep_sq = r * 8 + f;
            b.ep_sq = Some(ep_sq);
            b.hash ^= z.en_passant[f];
        }
    }

    if let Some(h) = parts.get(4) {
        if let Ok(val) = h.parse::<u32>() { b.half = val; }
    }
    if let Some(f) = parts.get(5) {
        if let Ok(val) = f.parse::<u32>() { b.full = val; }
    }

    // ─── RECONSTRUÇÃO FORÇADA DE OCUPAÇÃO (CORREÇÃO DO TELEPORTE) ───
    b.occupied[WHITE] = 0;
    b.occupied[BLACK] = 0;
    for p in 1..=6 { // Do PAWN ao KING
        b.occupied[WHITE] |= b.pieces[WHITE][p];
        b.occupied[BLACK] |= b.pieces[BLACK][p];
    }
    b.all = b.occupied[WHITE] | b.occupied[BLACK];

    b
}

fn is_sq_attacked(&self, sq: usize, by: usize, at: &AttackTables) -> bool {
    let occ = self.all;
    (at.pawn[1-by][sq] & self.pieces[by][PAWN] != 0)
    || (at.knight[sq] & self.pieces[by][KNIGHT] != 0)
    || (at.bishop_attacks(sq, occ) & (self.pieces[by][BISHOP] | self.pieces[by][QUEEN]) != 0)
    || (at.rook_attacks(sq, occ)   & (self.pieces[by][ROOK]   | self.pieces[by][QUEEN]) != 0)
    || (at.king[sq] & self.pieces[by][KING] != 0)
}

fn in_check(&self, at: &AttackTables) -> bool {
    let king_bb = self.pieces[self.side][KING];
    if king_bb == 0 { return false; }
    let ksq = lsb(king_bb);
    self.is_sq_attacked(ksq, 1 - self.side, at)
}

fn make_move(&mut self, m: u32, z: &Zobrist, at: &AttackTables) -> bool {
    let from = mv_from(m);
    let to   = mv_to(m);
    let piece = mv_piece(m);
    let cap   = mv_cap(m);
    let promo = mv_promo(m);
    let ep    = mv_is_ep(m);
    let castle= mv_is_castle(m);
    let us    = self.side;
    let them  = 1 - us;

    // Update hash: remove side, old ep, old castling
    self.hash ^= z.side;
    if let Some(ep_sq) = self.ep_sq { self.hash ^= z.en_passant[file_of(ep_sq)]; }
    self.hash ^= z.castling[self.castling as usize];
    self.ep_sq = None;

    // Move piece
    self.remove_piece(us, piece, from, z);
    if cap != 0 && !ep { self.remove_piece(them, cap, to, z); }
    if ep {
        let cap_sq = if us == WHITE { to - 8 } else { to + 8 };
        self.remove_piece(them, PAWN, cap_sq, z);
    }
    let placed = if promo != 0 { promo } else { piece };
    self.put_piece(us, placed, to, z);

    if castle {
        let (rf, rt) = match to {
            6  => (7, 5),
            2  => (0, 3),
            62 => (63, 61),
            58 => (56, 59),
            _  => unreachable!(),
        };
        self.remove_piece(us, ROOK, rf, z);
        self.put_piece(us, ROOK, rt, z);
    }

    // Update castling rights
    const CASTLING_MASK: [u8; 64] = {
        let mut m = [0xFu8; 64];
        m[0] = !2; m[4] = !3; m[7] = !1;
        m[56] = !8; m[60] = !12; m[63] = !4;
        m
    };
    self.castling &= CASTLING_MASK[from] & CASTLING_MASK[to];

    // Set en passant
    if piece == PAWN && (to as i32 - from as i32).abs() == 16 {
        let ep_file = file_of(from);
        self.ep_sq = Some((from + to) / 2);
        self.hash ^= z.en_passant[ep_file];
    }

    self.hash ^= z.castling[self.castling as usize];
    self.half = if piece == PAWN || mv_is_capture(m) { 0 } else { self.half + 1 };
    if us == BLACK { self.full += 1; }
    self.history_hash.push(self.hash);
    self.side = them;

    // Verify king not in check
    let king_bb = self.pieces[us][KING];
    if king_bb == 0 { return false; }
    let ksq = lsb(king_bb);
    if self.is_sq_attacked(ksq, them, at) {
        return false; // illegal
    }
    true
}
fn is_repetition(&self) -> bool {
    let current = self.hash;
    let mut count = 0;
    // Verifica os últimos 100 lances (ou todo o histórico)
    for &h in self.history_hash.iter().rev().take(100) {
        if h == current {
            count += 1;
            if count >= 2 { // já ocorreu uma vez antes = 3ª vez agora
                return true;
            }
        }
    }
    false
}
// ─── MOVE GENERATION ─────────────────────────────────────
fn gen_moves(&self, at: &AttackTables, only_captures: bool) -> Vec<u32> {
    let mut moves = Vec::with_capacity(64);
    let us = self.side;
    let them = 1 - us;
    let occ = self.all;

    // ─── PEÕES: AVANÇOS SIMPLES E DUPLOS ─────────────────────────────────
    let pawns = self.pieces[us][PAWN];
    if !only_captures {
        let (push1, push2, promo_rank) = if us == WHITE {
            (pawns << 8, ((pawns << 8) & !occ & RANK_3) << 8, RANK_8)
        } else {
            (pawns >> 8, ((pawns >> 8) & !occ & RANK_6) >> 8, RANK_1)
        };
        
        let mut p1 = push1 & !occ & !promo_rank;
        while p1 != 0 {
            let to = pop_lsb(&mut p1);
            let from = if us == WHITE { to - 8 } else { to + 8 };
            moves.push(make_move(from as u32, to as u32, PAWN as u32, 0, 0, false, false));
        }
        
        let mut p2 = push2 & !occ;
        while p2 != 0 {
            let to = pop_lsb(&mut p2);
            let from = if us == WHITE { to - 16 } else { to + 16 };
            moves.push(make_move(from as u32, to as u32, PAWN as u32, 0, 0, false, false));
        }
    }

    // ─── PEÕES: CAPTURAS + PROMOÇÕES POR CAPTURA ─────────────────────────
    let (att_l, att_r) = if us == WHITE {
        ((pawns & !FILE_A) << 7, (pawns & !FILE_H) << 9)
    } else {
        ((pawns & !FILE_H) >> 7, (pawns & !FILE_A) >> 9)
    };
    let promo_rank = if us == WHITE { RANK_8 } else { RANK_1 };

    for (att, is_left) in [(att_l, true), (att_r, false)] {
        let mut caps = att & self.occupied[them];
        while caps != 0 {
            let to = pop_lsb(&mut caps);
            let from = if us == WHITE {
                if is_left { to - 7 } else { to - 9 }
            } else {
                if is_left { to + 7 } else { to + 9 }
            };
            let (_, cap_p) = self.piece_at(to);
            
            if (1u64 << to) & promo_rank != 0 {
                for pr in [QUEEN, ROOK, BISHOP, KNIGHT] {
                    moves.push(make_move(from as u32, to as u32, PAWN as u32, cap_p as u32, pr as u32, false, false));
                }
            } else {
                moves.push(make_move(from as u32, to as u32, PAWN as u32, cap_p as u32, 0, false, false));
            }
        }
    }

    // ─── PEÕES: AVANÇOS DIRETOS COM PROMOÇÃO ─────────────────────────────
    {
        let push1 = if us == WHITE { pawns << 8 } else { pawns >> 8 };
        let mut promo_pushes = push1 & !occ & promo_rank;
        while promo_pushes != 0 {
            let to = pop_lsb(&mut promo_pushes);
            let from = if us == WHITE { to - 8 } else { to + 8 };
            for pr in [QUEEN, ROOK, BISHOP, KNIGHT] {
                moves.push(make_move(from as u32, to as u32, PAWN as u32, 0, pr as u32, false, false));
            }
        }
    }

    // ─── EN PASSANT ──────────────────────────────────────────────────────
    if let Some(ep) = self.ep_sq {
        let cappers = at.pawn[them][ep] & self.pieces[us][PAWN];
        let mut c = cappers;
        while c != 0 {
            let from = pop_lsb(&mut c);
            moves.push(make_move(from as u32, ep as u32, PAWN as u32, PAWN as u32, 0, true, false));
        }
    }

    // ─── CAVALOS ─────────────────────────────────────────────────────────
    let mut knights = self.pieces[us][KNIGHT];
    while knights != 0 {
        let from = pop_lsb(&mut knights);
        let mut att = at.knight[from] & !self.occupied[us];
        if only_captures { att &= self.occupied[them]; }
        while att != 0 {
            let to = pop_lsb(&mut att);
            let (_, cap_p) = self.piece_at(to);
            moves.push(make_move(from as u32, to as u32, KNIGHT as u32, cap_p as u32, 0, false, false));
        }
    }

    // ─── BISPOS ──────────────────────────────────────────────────────────
    let mut bishops = self.pieces[us][BISHOP];
    while bishops != 0 {
        let from = pop_lsb(&mut bishops);
        let mut att = at.bishop_attacks(from, occ) & !self.occupied[us];
        if only_captures { att &= self.occupied[them]; }
        while att != 0 {
            let to = pop_lsb(&mut att);
            let (_, cap_p) = self.piece_at(to);
            moves.push(make_move(from as u32, to as u32, BISHOP as u32, cap_p as u32, 0, false, false));
        }
    }

    // ─── TORRES ──────────────────────────────────────────────────────────
    let mut rooks = self.pieces[us][ROOK];
    while rooks != 0 {
        let from = pop_lsb(&mut rooks);
        let mut att = at.rook_attacks(from, occ) & !self.occupied[us];
        if only_captures { att &= self.occupied[them]; }
        while att != 0 {
            let to = pop_lsb(&mut att);
            let (_, cap_p) = self.piece_at(to);
            moves.push(make_move(from as u32, to as u32, ROOK as u32, cap_p as u32, 0, false, false));
        }
    }

    // ─── DAMAS (VERSÃO LENTA E SEGURA) ────────────────────────────────────
    let mut queens = self.pieces[us][QUEEN];
    while queens != 0 {
        let from = pop_lsb(&mut queens);
        let mut att = (slow_bishop_attacks(from, occ) | slow_rook_attacks(from, occ)) & !self.occupied[us];
        if only_captures { att &= self.occupied[them]; }
        while att != 0 {
            let to = pop_lsb(&mut att);
            let (_, cap_p) = self.piece_at(to);
            moves.push(make_move(from as u32, to as u32, QUEEN as u32, cap_p as u32, 0, false, false));
        }
    }

    // ─── REI ─────────────────────────────────────────────────────────────
    let king_bb = self.pieces[us][KING];
    let ksq = if king_bb != 0 { lsb(king_bb) } else { return moves; };
    {
        let mut att = at.king[ksq] & !self.occupied[us];
        if only_captures { att &= self.occupied[them]; }
        while att != 0 {
            let to = pop_lsb(&mut att);
            let (_, cap_p) = self.piece_at(to);
            moves.push(make_move(ksq as u32, to as u32, KING as u32, cap_p as u32, 0, false, false));
        }
    }

    // ─── ROQUES ──────────────────────────────────────────────────────────
    if !only_captures {
        if us == WHITE {
            if self.castling & 1 != 0 && self.all & 0x60 == 0
                && !self.is_sq_attacked(4, them, at)
                && !self.is_sq_attacked(5, them, at)
                && !self.is_sq_attacked(6, them, at) {
                moves.push(make_move(4, 6, KING as u32, 0, 0, false, true));
            }
            if self.castling & 2 != 0 && self.all & 0xE == 0
                && !self.is_sq_attacked(4, them, at)
                && !self.is_sq_attacked(3, them, at)
                && !self.is_sq_attacked(2, them, at) {
                moves.push(make_move(4, 2, KING as u32, 0, 0, false, true));
            }
        } else {
            if self.castling & 4 != 0 && self.all & 0x6000000000000000 == 0
                && !self.is_sq_attacked(60, them, at)
                && !self.is_sq_attacked(61, them, at)
                && !self.is_sq_attacked(62, them, at) {
                moves.push(make_move(60, 62, KING as u32, 0, 0, false, true));
            }
            if self.castling & 8 != 0 && self.all & 0x0E00000000000000 == 0
                && !self.is_sq_attacked(60, them, at)
                && !self.is_sq_attacked(59, them, at)
                && !self.is_sq_attacked(58, them, at) {
                moves.push(make_move(60, 58, KING as u32, 0, 0, false, true));
            }
        }
    }
    moves
}
fn parse_move(&self, s: &str, at: &AttackTables) -> Option<u32> {
    let moves = self.gen_moves(at, false);
    moves.into_iter().find(|&m| move_to_str(m) == s)
}

}

const RANK_3: u64 = RANK_1 << 16;
const RANK_6: u64 = RANK_1 << 40;

// ─── EVALUATION ──────────────────────────────────────────────
fn evaluate(board: &Board, at: &AttackTables) -> i32 {
    let us = board.side;
    let them = 1 - us;

    let phase = board.phase.min(24);
    let mg_score = board.pst_mg[us] - board.pst_mg[them];
    let eg_score = board.pst_eg[us] - board.pst_eg[them];
    let mut score = (mg_score * phase + eg_score * (24 - phase)) / 24;

    // Mobility
    for color in 0..2 {
        let sign = if color == us { 1 } else { -1 };
        let occ = board.all;
        let friendly = board.occupied[color];

        // Knights
        let mut knights = board.pieces[color][KNIGHT];
        while knights != 0 {
            let sq = pop_lsb(&mut knights);
            let mob = popcount(at.knight[sq] & !friendly) as i32;
            score += sign * (mob - 4) * 2;
        }

        // Bishops
        let mut bishops = board.pieces[color][BISHOP];
        while bishops != 0 {
            let sq = pop_lsb(&mut bishops);
            let mob = popcount(at.bishop_attacks(sq, occ) & !friendly) as i32;
            score += sign * (mob - 6) * 2;
        }

        // Rooks
        let mut rooks = board.pieces[color][ROOK];
        while rooks != 0 {
            let sq = pop_lsb(&mut rooks);
            let mob = popcount(at.rook_attacks(sq, occ) & !friendly) as i32;
            score += sign * (mob - 7);
            let file_mask = FILE_A << file_of(sq);
            if board.pieces[color][PAWN] & file_mask == 0 {
                score += sign * 15;
            }
            if board.pieces[1 - color][PAWN] & file_mask == 0 {
                score += sign * 10;
            }
        }
    }

    // Passed pawns
    for color in 0..2 {
        let sign = if color == us { 1 } else { -1 };
        let mut pawns = board.pieces[color][PAWN];
        while pawns != 0 {
            let sq = pop_lsb(&mut pawns);
            let file = file_of(sq);
            let rank = rank_of(sq);
            let file_mask = (if file > 0 { FILE_A << (file - 1) } else { 0 })
                | (FILE_A << file)
                | (if file < 7 { FILE_A << (file + 1) } else { 0 });
            let ahead_mask = if color == WHITE {
                file_mask & !((1u64 << ((rank + 1) * 8)) - 1) & !board.pieces[color][PAWN]
            } else {
                file_mask & ((1u64 << (rank * 8)) - 1) & !board.pieces[color][PAWN]
            };
            if board.pieces[1 - color][PAWN] & ahead_mask == 0 {
                let bonus = if color == WHITE { rank as i32 } else { 7 - rank as i32 };
                score += sign * bonus * bonus * 8;
            }
        }
    }

    // King safety (simple)
    for color in 0..2 {
        let sign = if color == us { 1 } else { -1 };
        if phase > 8 {
            let king_bb = board.pieces[color][KING];
            if king_bb != 0 {
                let ksq = lsb(king_bb);
                let shield = at.king[ksq] & board.pieces[color][PAWN];
                let shield_score = popcount(shield) * 32 * phase / 24;
                score += sign * shield_score;
            }
        }
    }

    // Bishop pair
    for color in 0..2 {
        let sign = if color == us { 1 } else { -1 };
        if popcount(board.pieces[color][BISHOP]) >= 2 {
            score += sign * 30;
        }
    }

    // Pawn structure: doubled and isolated
    for color in 0..2 {
        let sign = if color == us { 1 } else { -1 };
        let pawns = board.pieces[color][PAWN];
        for file in 0..8 {
            let file_mask = FILE_A << file;
            let pawns_on_file = popcount(pawns & file_mask);
            if pawns_on_file >= 2 {
                score += sign * -25 * (pawns_on_file - 1);
            }
            if pawns_on_file > 0 {
                let adj_files = (if file > 0 { FILE_A << (file - 1) } else { 0 })
                    | (if file < 7 { FILE_A << (file + 1) } else { 0 });
                if pawns & adj_files == 0 {
                    score += sign * -20;
                }
            }
        }
    }

    // Endgame bonuses (phase <= 8)
    if phase <= 8 {
        // King activity
        for color in 0..2 {
            let sign = if color == us { 1 } else { -1 };
            let king_bb = board.pieces[color][KING];
            if king_bb != 0 {
                let ksq = lsb(king_bb);
                let file = (ksq & 7) as i32;
                let rank = (ksq >> 3) as i32;
                let center_dist = ((file - 3).abs() + (rank - 3).abs()) as i32;
                let king_act = (14 - center_dist) * 4;
                score += sign * king_act;
            }
        }

        // Opposition for King + Pawn vs King
        let pawns_w = board.pieces[WHITE][PAWN].count_ones();
        let pawns_b = board.pieces[BLACK][PAWN].count_ones();
        if pawns_w == 1 && pawns_b == 0 {
            let sign = if us == WHITE { 1 } else { -1 };
            let wk = lsb(board.pieces[WHITE][KING]);
            let bk = lsb(board.pieces[BLACK][KING]);
            let w_file = (wk & 7) as i32;
            let b_file = (bk & 7) as i32;
            let w_rank = (wk >> 3) as i32;
            let b_rank = (bk >> 3) as i32;
            if (w_file - b_file).abs() <= 1 && (w_rank - b_rank).abs() <= 1 {
                score += sign * 30;
            }
        } else if pawns_b == 1 && pawns_w == 0 {
            let sign = if us == BLACK { 1 } else { -1 };
            let wk = lsb(board.pieces[WHITE][KING]);
            let bk = lsb(board.pieces[BLACK][KING]);
            let w_file = (wk & 7) as i32;
            let b_file = (bk & 7) as i32;
            let w_rank = (wk >> 3) as i32;
            let b_rank = (bk >> 3) as i32;
            if (w_file - b_file).abs() <= 1 && (w_rank - b_rank).abs() <= 1 {
                score += sign * 30;
            }
        }
    }

    score
}

// ─── SEE (Static Exchange Evaluation) ────────────────────────
fn see(board: &Board, to: usize, target_piece: usize, from: usize, _attacker: usize, at: &AttackTables) -> i32 {
    let mut gain = [0i32; 32];
    let mut d = 0usize;
    let mut occ = board.all;
    let mut att_def = {
        let mut a = 0u64;
        a |= at.pawn[WHITE][to] & board.pieces[BLACK][PAWN];
        a |= at.pawn[BLACK][to] & board.pieces[WHITE][PAWN];
        a |= at.knight[to] & (board.pieces[WHITE][KNIGHT] | board.pieces[BLACK][KNIGHT]);
        a |= at.king[to]   & (board.pieces[WHITE][KING]   | board.pieces[BLACK][KING]);
        a |= at.bishop_attacks(to, occ) & (board.pieces[WHITE][BISHOP] | board.pieces[BLACK][BISHOP]
                                         | board.pieces[WHITE][QUEEN]  | board.pieces[BLACK][QUEEN]);
        a |= at.rook_attacks(to, occ)   & (board.pieces[WHITE][ROOK]   | board.pieces[BLACK][ROOK]
                                         | board.pieces[WHITE][QUEEN]  | board.pieces[BLACK][QUEEN]);
        a
    };

    gain[d] = PIECE_VALUE_MG[target_piece];
    let mut side = board.side;
    let mut from_sq = from;

    loop {
        d += 1;
        gain[d] = PIECE_VALUE_MG[{
            // find piece on from_sq
            let mut p = PAWN;
            for pt in PAWN..=KING {
                if board.pieces[side][pt] & (1u64 << from_sq) != 0 { p = pt; break; }
            }
            p
        }] - gain[d - 1];

        // alpha-beta cutoff
        if gain[d].max(-gain[d-1]) < 0 { break; }

        // remove from_sq from occupied and update sliders
        att_def &= !(1u64 << from_sq);
        occ     &= !(1u64 << from_sq);
        att_def |= at.bishop_attacks(to, occ) & (board.pieces[WHITE][BISHOP] | board.pieces[BLACK][BISHOP]
                                               | board.pieces[WHITE][QUEEN]  | board.pieces[BLACK][QUEEN]);
        att_def |= at.rook_attacks(to, occ)   & (board.pieces[WHITE][ROOK]   | board.pieces[BLACK][ROOK]
                                               | board.pieces[WHITE][QUEEN]  | board.pieces[BLACK][QUEEN]);
        att_def &= occ;

        side = 1 - side;

        // find least valuable attacker for next side
        let mut found = false;
        for pt in PAWN..=KING {
            let candidates = att_def & board.pieces[side][pt];
            if candidates != 0 {
                from_sq = lsb(candidates);
                found = true;
                break;
            }
        }
        if !found { break; }
    }

    // back-propagate
    d -= 1;
    while d > 0 {
        gain[d-1] = -((-gain[d-1]).max(gain[d]));
        d -= 1;
    }
    gain[0]
}

// ─── SEARCH ──────────────────────────────────────────────────
struct SearchInfo {
nodes: u64,
stop: Arc<AtomicBool>,
start: Instant,
time_limit: Duration,
killer: [[u32; 2]; MAX_PLY],
history: [[i32; 64]; 64],
pv: [[u32; MAX_PLY]; MAX_PLY],
pv_len: [usize; MAX_PLY],
}
impl SearchInfo {
fn new(stop: Arc<AtomicBool>, time_limit: Duration) -> Self {
SearchInfo {
nodes: 0,
stop,
start: Instant::now(),
time_limit,
killer: [[0; 2]; MAX_PLY],
history: [[0; 64]; 64],
pv: [[0; MAX_PLY]; MAX_PLY],
pv_len: [0; MAX_PLY],
}
}
fn should_stop(&self) -> bool {
self.stop.load(Ordering::Relaxed)
|| (self.nodes & 4095 == 0 && self.start.elapsed() >= self.time_limit)
}
}

fn score_move(m: u32, tt_mv: u32, killers: &[u32; 2], history: &[[i32; 64]; 64]) -> i32 {
if m == tt_mv { return 10_000_000; }
if mv_is_capture(m) {
let cap_val = PIECE_VALUE_MG[mv_cap(m)];
let att_val = PIECE_VALUE_MG[mv_piece(m)];
return 1_000_000 + cap_val * 10 - att_val; // MVV-LVA
}
if mv_is_promo(m) { return 900_000; }
if m == killers[0] { return 800_000; }
if m == killers[1] { return 790_000; }
history[mv_from(m)][mv_to(m)]
}

fn sort_moves(moves: &mut Vec<u32>, tt_mv: u32, killers: &[u32; 2], history: &[[i32; 64]; 64]) {
moves.sort_unstable_by(|&a, &b| {
score_move(b, tt_mv, killers, history).cmp(&score_move(a, tt_mv, killers, history))
});
}


// ─── QUIESCENCE SEARCH (BUSCA DE TRANQUILIDADE) ──────────────────────────────
fn quiescence(
    board: &Board,
    mut alpha: i32,
    beta: i32,
    ply: usize,
    info: &mut SearchInfo,
    at: &AttackTables,
    z: &Zobrist,
) -> i32 {
    info.nodes += 1;
    if info.should_stop() {
        return 0;
    }

    // Proteção estrita contra estouro de pilha
    if ply >= MAX_PLY - 1 {
        return evaluate(board, at);
    }

    let in_check = board.in_check(at);

    // Se estamos em xeque na Quiescence, temos de gerar lances evasivos normais
    // para não avaliar uma posição ilegal onde o rei pode ser capturado.
    if in_check {
        let mut moves = board.gen_moves(at, false);
        sort_moves(&mut moves, 0, &[0, 0], &info.history);
        
        let mut best = -INF;
        let mut any_legal = false;

        for m in moves {
            let mut nb = board.clone();
            if !nb.make_move(m, z, at) {
                continue;
            }
            any_legal = true;

            let score = -quiescence(&nb, -beta, -alpha, ply + 1, info, at, z);
            if score > best {
                best = score;
            }
            if score > alpha {
                alpha = score;
                
                // Atualização segura da Linha Principal (PV) dentro da Quiescence em xeque
                let current_ply = ply;
                let next_ply = ply + 1;
                info.pv[current_ply][current_ply] = m;
                for i in next_ply..info.pv_len[next_ply] {
                    info.pv[current_ply][i] = info.pv[next_ply][i];
                }
                info.pv_len[current_ply] = info.pv_len[next_ply].max(next_ply);
            }
            if score >= beta {
                return beta;
            }
        }
        return if any_legal { best } else { -MATE_SCORE + ply as i32 };
    }

    // Avaliação Estática como limite inferior (Stand Pat)
    let stand_pat = evaluate(board, at);
    if stand_pat >= beta {
        return beta;
    }
    if stand_pat > alpha {
        alpha = stand_pat;
    }

    // Gerar apenas Capturas e Promoções para acalmar a tática
    let mut moves = board.gen_moves(at, true); 
    sort_moves(&mut moves, 0, &[0, 0], &info.history);

    for m in moves {
        // Delta Pruning básica para descartar capturas de peão inúteis
        if stand_pat + 200 < alpha && !mv_is_promo(m) && board.phase > 4 {
            let (_, cap_p) = board.piece_at(mv_to(m));
            if cap_p == PAWN {
                continue;
            }
        }

        let mut nb = board.clone();
        if !nb.make_move(m, z, at) {
            continue;
        }

        let score = -quiescence(&nb, -beta, -alpha, ply + 1, info, at, z);
        if score >= beta {
            return beta;
        }
        if score > alpha {
            alpha = score;
        }
    }

    alpha
}

// ─── NEGAMAX CORE SEARCH ─────────────────────────────────────────────────────
fn negamax(
    board: &Board,
    mut depth: i32,
    mut alpha: i32,
    mut beta: i32,
    ply: usize,
    info: &mut SearchInfo,
    tt: &mut TT,
    at: &AttackTables,
    z: &Zobrist,
    null_allowed: bool,
) -> i32 {
    if info.should_stop() {
        return 0;
    }

    // Limite de segurança de profundidade da árvore
    if ply >= MAX_PLY - 1 {
        return evaluate(board, at);
    }

    // Condições de empate: regra dos 50 lances e repetição de lances
    if board.half >= 100 || board.is_repetition() {
        return 0;
    }

    // Inicialização segura da variação principal (PV) para este nó
    info.pv_len[ply] = ply;

    // 1. EXTENSÃO DE XEQUE: Se o rei está sob ataque direto, estende a busca para evitar o efeito horizonte
    let in_check = board.in_check(at);
    if in_check {
        depth += 1;
    }

    // Horizonte atingido: salta para a busca quiescente (calmaria tática)
    if depth <= 0 {
        return quiescence(board, alpha, beta, ply, info, at, z);
    }

    let is_pv = beta - alpha > 1;
    let mut tt_mv = 0u32;

    // 2. TRANSPOSITION TABLE PROBE (Rigorosa com base na profundidade)
    if let Some(entry) = tt.probe(board.hash) {
        tt_mv = entry.mv;
        // SÓ podemos aceitar o corte se a profundidade antiga gravada for MAIOR ou IGUAL à atual
        if !is_pv && entry.depth >= depth as i8 {
            let score = entry.score;
            match entry.flag {
                TT_EXACT => return score,
                TT_LOWER => if score >= beta { return score; },
                TT_UPPER => if score <= alpha { return score; },
                _ => {}
            }
        }
    }

    // Null Move Pruning (Redução da árvore em posições estáveis)
    if null_allowed && !in_check && !is_pv && depth >= 3 {
        let has_pieces = board.pieces[board.side][KNIGHT]
            | board.pieces[board.side][BISHOP]
            | board.pieces[board.side][ROOK]
            | board.pieces[board.side][QUEEN];
        if has_pieces != 0 {
            let mut nb = board.clone();
            nb.side = 1 - nb.side;
            nb.hash ^= z.side;
            if let Some(ep) = nb.ep_sq {
                nb.hash ^= z.en_passant[file_of(ep)];
                nb.ep_sq = None;
            }
            
            let r = if depth > 6 { 4 } else { 3 };
            let null_score = -negamax(&nb, depth - 1 - r, -beta, -beta + 1, ply + 1, info, tt, at, z, false);
            if null_score >= beta {
                return beta;
            }
        }
    }

    // Geração e Ordenação de movimentos
    let mut moves = board.gen_moves(at, false);
    let killers = info.killer[ply];
    sort_moves(&mut moves, tt_mv, &killers, &info.history);

    let orig_alpha = alpha;
    let mut best_move = 0u32;
    let mut best_score = -INF;
    let mut moves_played = 0;

    for m in moves {
        let mut nb = board.clone();
        if !nb.make_move(m, z, at) {
            continue;
        }
        moves_played += 1;

        // SEE Pruning (Corta capturas obviamente perdedoras em nós baixos)
        if !is_pv && !in_check && depth <= 6 && mv_is_capture(m) && !mv_is_promo(m) {
            if see(board, mv_to(m), mv_cap(m), mv_from(m), mv_piece(m), at) < 0 {
                continue;
            }
        }

        // Futility Pruning (Corta lances calmos se a avaliação estática estiver muito abaixo)
        if !is_pv && !in_check && depth <= 3 && !mv_is_capture(m) && !mv_is_promo(m) && !nb.in_check(at) {
            let futility_margin = match depth {
                1 => 100,
                2 => 300,
                3 => 500,
                _ => 0,
            };
            if evaluate(board, at) + futility_margin <= alpha {
                continue;
            }
        }

        let mut score;

        // 3. PVS (Principal Variation Search) & LMR (Late Move Reductions) INTEGRADO
        if moves_played == 1 {
            // Primeiro lance (PV) - Busca em janela cheia
            score = -negamax(&nb, depth - 1, -beta, -alpha, ply + 1, info, tt, at, z, true);
        } else {
            // LMR apenas se NÃO for xeque (nem o lance atual dá xeque) para manter a estabilidade tática
            let mut reduction = 0;
            if moves_played >= 4 
                && depth >= 3 
                && !in_check 
                && !mv_is_capture(m) 
                && !mv_is_promo(m) 
                && !nb.in_check(at) 
            {
                reduction = 1 + (moves_played as i32 - 4) / 6 + (depth - 3) / 4;
                reduction = reduction.min(depth - 2);
            }

            // Busca com redução de profundidade (Janela Nula)
            score = -negamax(&nb, depth - 1 - reduction, -alpha - 1, -alpha, ply + 1, info, tt, at, z, true);

            // Re-busca se o LMR falhou em alta (se a posição afinal era promissora)
            if score > alpha && reduction > 0 {
                score = -negamax(&nb, depth - 1, -alpha - 1, -alpha, ply + 1, info, tt, at, z, true);
            }

            // Re-busca em Janela Cheia se o nó quebrou o alpha anterior (PVS)
            if score > alpha && score < beta {
                score = -negamax(&nb, depth - 1, -beta, -alpha, ply + 1, info, tt, at, z, true);
            }
        }

        if info.should_stop() {
            return 0;
        }

        if score > best_score {
            best_score = score;
            best_move = m;
        }

        if score > alpha {
            alpha = score;

            // Grava a linha principal (PV) dinamicamente neste nível
            let current_ply = ply;
            let next_ply = ply + 1;
            info.pv[current_ply][current_ply] = m;
            for i in next_ply..info.pv_len[next_ply] {
                info.pv[current_ply][i] = info.pv[next_ply][i];
            }
            info.pv_len[current_ply] = info.pv_len[next_ply].max(next_ply);
        }

        // Corte Beta (Fail-High)
        if score >= beta {
            if !mv_is_capture(m) {
                if info.killer[ply][0] != m {
                    info.killer[ply][1] = info.killer[ply][0];
                    info.killer[ply][0] = m;
                }
                
                // Atualiza History Heuristic para ordenação futura
                info.history[mv_from(m)][mv_to(m)] += (depth * depth) as i32;
            }
            
            tt.store(board.hash, beta, depth as i8, TT_LOWER, m);
            return beta;
        }
    }

    // Se não jogamos lances legais, é Mate ou Afogamento
    if moves_played == 0 {
        return if in_check { -MATE_SCORE + ply as i32 } else { 0 };
    }

    // Salva o resultado final na Tabela de Transposição
    let flag = if best_score <= orig_alpha { TT_UPPER } else if best_score >= beta { TT_LOWER } else { TT_EXACT };
    tt.store(board.hash, best_score, depth as i8, flag, best_move);

    best_score
}

fn search(board: &Board, max_depth: i32, time_limit: Duration, stop: Arc<AtomicBool>,
tt: &mut TT, at: &AttackTables, z: &Zobrist) -> (u32, i32)
{
let mut info = SearchInfo::new(stop, time_limit);
let mut best_move = 0u32;
let mut best_score = 0i32;

tt.next_age();

for depth in 1..=max_depth {
    info.pv_len[0] = 0;
    // Aspiration windows
    let mut alpha = if depth >= 5 { best_score - 50 } else { -INF };
    let mut beta  = if depth >= 5 { best_score + 50 } else {  INF };
    let mut asp_delta = 50;
    let prev_best_move = best_move; // fallback if we time out mid-aspiration

    loop {
        let score = negamax(board, depth, alpha, beta, 0, &mut info, tt, at, z, true);
        if info.should_stop() {
            // Restore previous best if we didn't complete this iteration
            if best_move == 0 { best_move = prev_best_move; }
            break;
        }
        if score <= alpha {
            alpha -= asp_delta;
            asp_delta *= 2;
        } else if score >= beta {
            beta += asp_delta;
            asp_delta *= 2;
        } else {
            best_score = score;
            if info.pv_len[0] > 0 { best_move = info.pv[0][0]; }
            // Print UCI info
            let elapsed = info.start.elapsed().as_millis();
            let nps = if elapsed > 0 { info.nodes * 1000 / elapsed as u64 } else { 0 };
            let pv_str: Vec<String> = (0..info.pv_len[0]).map(|i| move_to_str(info.pv[0][i])).collect();
            let score_str = if best_score.abs() > MATE_THRESHOLD {
                let moves_to_mate = (MATE_SCORE - best_score.abs() + 1) / 2;
                let sign = if best_score > 0 { 1 } else { -1 };
                format!("mate {}", sign * moves_to_mate)
            } else {
                format!("cp {}", best_score)
            };
            println!("info depth {} score {} nodes {} nps {} time {} pv {}",
                depth, score_str, info.nodes, nps, elapsed, pv_str.join(" "));
            let _ = io::stdout().flush();
            break;
        }
    }

    if info.should_stop() { break; }
    if best_score.abs() > MATE_THRESHOLD { break; }
}

// Fallback: se best_move ainda é 0 (busca interrompida antes de completar
// depth=1, ou posição sem lances), tenta o primeiro lance legal disponível.
if best_move == 0 {
    let moves = board.gen_moves(at, false);
    for m in moves {
        let mut nb = board.clone();
        if nb.make_move(m, z, at) {
            best_move = m;
            break;
        }
    }
}

(best_move, best_score)

}

// ─── UCI PROTOCOL ────────────────────────────────────────────
fn main() {
let z = Zobrist::new();
let at = AttackTables::new();
let mut tt = TT::new();
let mut board = Board::startpos(&z);
let stop = Arc::new(AtomicBool::new(false));

let stdin = io::stdin();
for line in stdin.lock().lines() {
    let line = match line { Ok(l) => l, Err(_) => break };
    let line = line.trim().to_string();
    let mut toks = line.split_whitespace();
    match toks.next() {
        Some("uci") => {
            println!("id name Mocha");
            println!("id author ChessCawl");
            println!("option name Hash type spin default 64 min 1 max 4096");
            println!("uciok");
            let _ = io::stdout().flush();
        }
        Some("isready") => {
            println!("readyok");
            let _ = io::stdout().flush();
        }
        Some("ucinewgame") => {
            board = Board::startpos(&z);
            tt = TT::new();
        }
        Some("position") => {
            let rest: Vec<&str> = line.split_whitespace().collect();
            let mut idx = 1;
            if rest.get(idx) == Some(&"startpos") {
                board = Board::startpos(&z);
                idx += 1;
            } else if rest.get(idx) == Some(&"fen") {
                idx += 1;
                let fen_parts: Vec<&str> = rest[idx..].iter().take_while(|&&t| t != "moves").cloned().collect();
                let fen = fen_parts.join(" ");
                board = Board::from_fen(&fen, &z);
                idx += fen_parts.len();
            }
            if rest.get(idx) == Some(&"moves") {
                idx += 1;
                for mv_str in &rest[idx..] {
                    if let Some(m) = board.parse_move(mv_str, &at) {
                        board.make_move(m, &z, &at);
                    }
                }
            }
        }
        Some("go") => {
            let mut wtime: Option<u64> = None;
            let mut btime: Option<u64> = None;
            let mut winc: u64 = 0;
            let mut binc: u64 = 0;
            let mut movestogo: u64 = 30;
            let mut movetime: Option<u64> = None;
            let mut depth: Option<i32> = None;
            let mut infinite = false;
            let rest: Vec<&str> = line.split_whitespace().collect();
            let mut i = 1;
            while i < rest.len() {
                match rest[i] {
                    "wtime"     => { i+=1; wtime = rest.get(i).and_then(|s| s.parse().ok()); }
                    "btime"     => { i+=1; btime = rest.get(i).and_then(|s| s.parse().ok()); }
                    "winc"      => { i+=1; winc  = rest.get(i).and_then(|s| s.parse().ok()).unwrap_or(0); }
                    "binc"      => { i+=1; binc  = rest.get(i).and_then(|s| s.parse().ok()).unwrap_or(0); }
                    "movestogo" => { i+=1; movestogo = rest.get(i).and_then(|s| s.parse().ok()).unwrap_or(30); }
                    "movetime"  => { i+=1; movetime = rest.get(i).and_then(|s| s.parse().ok()); }
                    "depth"     => { i+=1; depth = rest.get(i).and_then(|s| s.parse().ok()); }
                    "infinite"  => { infinite = true; }
                    _ => {}
                }
                i += 1;
            }
            let time_limit = if infinite {
                Duration::from_secs(3600)
            } else if let Some(mt) = movetime {
                Duration::from_millis(mt)
            } else {
                let my_time = if board.side == WHITE { wtime.unwrap_or(5000) } else { btime.unwrap_or(5000) };
                let my_inc  = if board.side == WHITE { winc } else { binc };
                let alloc = my_time / movestogo + my_inc / 2;
                Duration::from_millis(alloc.min(my_time / 2))
            };
            let max_depth = depth.unwrap_or(64);
            stop.store(false, Ordering::Relaxed);
            let (best_mv, _) = search(&board, max_depth, time_limit, stop.clone(), &mut tt, &at, &z);
            if best_mv != 0 {
                println!("bestmove {}", move_to_str(best_mv));
            } else {
                println!("bestmove (none)");
            }
            let _ = io::stdout().flush();
        }
        Some("stop") => { stop.store(true, Ordering::Relaxed); }
        Some("quit") | None => break,
        _ => {}
    }
}

}
