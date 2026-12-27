/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Defs
public import TauCeti.Data.Nat.SumRange

/-!
# Inverse certificates modulo a prime, computed by the kernel

To show that an integer matrix `B` of size `t × w` has a square submatrix of size `t` invertible
modulo a prime `p`, it suffices to exhibit `t` columns of `B` and a matrix `C` with `C * B' = 1`
modulo `p`, where `B'` is the submatrix of `B` formed by these columns. This file computes such a
pair by row reduction modulo `p`, in a form that the kernel evaluates.

The computation is a search and is not proved correct. A proof uses its output only through an
identity `C * B' = 1` between packed matrices (`TauCeti.PackedMatrix`), checked by
`decide +kernel` and transported to matrices over `ZMod p` by
`TauCeti.PackedMatrix.isUnit_toMatrix_of_mul_eq_one`; a wrong output makes that check fail.

Each row of the matrix `B` extended by the identity matrix is stored in one natural number, with
every entry in a field of `b` bits (`TauCeti.InverseCertificate.field`), so that adding a multiple
of one row to another is one multiplication and one addition of natural numbers, which the kernel
performs on binary representations. These additions are not reduced modulo `p`: an entry grows by
less than `p ^ 2` in each step, and the fields are wide enough for all the steps
(`TauCeti.InverseCertificate.compute`). Only the pivot row of a step is reduced, entry by entry.
The rows of the inverse are returned as the numbers whose digits in base `p` are their entries, so
that an entry is read in a few operations of `ℕ` (`TauCeti.InverseCertificate.inverse`).

## Main definitions

* `TauCeti.InverseCertificate.compute`: the pivot columns and the inverse modulo `p` of the
  submatrix they form, by row reduction of a `t × w` matrix.
* `TauCeti.InverseCertificate.inverse`, `TauCeti.InverseCertificate.pivot`: the inverse and the
  pivot columns of a certificate, as functions of natural indices.
-/

public section

namespace TauCeti

namespace InverseCertificate

/-- Field `c` of `b` bits of the natural number `x`: the entry in column `c` of a row stored with
`b` bits for each entry. -/
@[expose]
def field (b x c : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight x (Nat.mul b c)) (Nat.pow 2 b)

/-- The row of length `len`, stored with `b` bits for each entry, whose entries are those of `row`
multiplied by `s` and reduced modulo `p`. -/
@[expose]
def scaleRow (p b s row len : ℕ) : ℕ :=
  Nat.sumRange (fun k ↦
    Nat.mul (Nat.mod (Nat.mul s (field b row k)) p) (Nat.pow 2 (Nat.mul b k))) len

/-- One step of row reduction modulo the prime `p` at the column `c`, on rows of length `len`
stored with `b` bits for each entry. The state consists of the rows without a pivot yet and of the
pivot rows with their pivot columns. A row with an entry in column `c` that is nonzero modulo `p`
is scaled to have entry `1` there and reduced modulo `p`, and a multiple of it is added to every
other row to make its entry in column `c` divisible by `p`. -/
@[expose]
def reduceStep (p b len c : ℕ) (st : List ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  match st.1.span (fun row ↦ Nat.beq (Nat.mod (field b row c) p) 0) with
  | (_, []) => st
  | (pre, piv :: post) =>
    let piv := scaleRow p b (Nat.mod (Nat.pow (field b piv c) (p - 2)) p) piv len
    let clear := fun row : ℕ ↦ Nat.add row (Nat.mul (Nat.sub p (Nat.mod (field b row c) p)) piv)
    ((pre ++ post).map clear, st.2.map (fun x ↦ (x.1, clear x.2)) ++ [(c, piv)])

/-- Row reduction modulo `p` of the `t × w` matrix `B`, extended by the identity matrix of size
`t`: the list of pivot columns, and the rows of the transformation matrix in the same order, each
as the number whose digits in base `p` are its entries. When `B` has `t` pivots, the
transformation matrix is the inverse modulo `p` of the submatrix of `B` formed by the pivot
columns.

Every entry is stored in a field of `Nat.log2 ((w + 1) * p * p) + 1` bits. Entries start below
`p`, and each of the at most `w` steps adds to an entry less than `p ^ 2`, so no field overflows. -/
@[expose]
def compute (p t w : ℕ) (B : ℕ → ℕ → ℕ) : List ℕ × List ℕ :=
  let b := Nat.log2 ((w + 1) * p * p) + 1
  let rows := (List.range t).map fun i ↦
    Nat.add (Nat.sumRange (fun c ↦ Nat.mul (Nat.mod (B i c) p) (Nat.pow 2 (Nat.mul b c))) w)
      (Nat.pow 2 (Nat.mul b (Nat.add w i)))
  let st := (List.range w).foldl (fun st c ↦ reduceStep p b (w + t) c st) (rows, [])
  (st.2.map Prod.fst, st.2.map fun x ↦
    Nat.sumRange (fun k ↦ Nat.mul (Nat.mod (field b x.2 (Nat.add w k)) p) (Nat.pow p k)) t)

/-- The inverse matrix modulo `p` of a certificate, as a function of two natural indices: the
entry `(i, k)` is digit `k` in base `p` of row `i`. -/
@[expose]
def inverse (p : ℕ) (cert : List ℕ × List ℕ) (i k : ℕ) : ℕ :=
  Nat.mod (Nat.div (cert.2.getD i 0) (Nat.pow p k)) p

/-- The pivot columns of a certificate, as a function of a natural index. -/
@[expose]
def pivot (cert : List ℕ × List ℕ) (k : ℕ) : ℕ :=
  cert.1.getD k 0

end InverseCertificate

end TauCeti
