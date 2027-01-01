/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Commutators with diagonal matrices

This file computes the commutator `⁅A, B⁆ = A * B - B * A` of square matrices when one of them is
diagonal. Commutation with a diagonal matrix `A` scales the `(a, b)` entry by `A a a - A b b`, so
two diagonal matrices commute, and the multiples of a matrix unit satisfy an eigenvector equation.

The formulas need neither a unit nor associativity of the coefficients, only
`[NonUnitalNonAssocCommRing R]`. Commutativity is needed: already for `1 × 1` matrices, all of which
are diagonal, the commutator is that of the entries.

## Main results

* `TauCeti.lie_eq_zero_of_isDiag`: two diagonal matrices have vanishing commutator.
* `TauCeti.lie_apply_of_isDiag`: commutation with a diagonal matrix `A` is entrywise scaling, by
  `A a a - A b b` in the `(a, b)` entry; `TauCeti.lie_apply_of_isDiag_right` is the version for
  `⁅B, A⁆`.
* `TauCeti.lie_single_of_isDiag`: for diagonal `A`, every multiple of the matrix unit `Eᵢⱼ`
  satisfies the eigenvector equation of `ad A` with scalar the difference `A i i - A j j`.
-/

public section

namespace TauCeti

open Matrix

variable {R : Type*} [NonUnitalNonAssocCommRing R] {n : Type*} [Fintype n]

/-- Two diagonal matrices commute, so their commutator vanishes. -/
theorem lie_eq_zero_of_isDiag {A B : Matrix n n R} (hA : A.IsDiag) (hB : B.IsDiag) :
    ⁅A, B⁆ = 0 := by
  classical
  rw [← hA.diagonal_diag, ← hB.diagonal_diag]
  exact (commute_diagonal _ _).lie_eq

/-- Commutation with a diagonal matrix `A` is entrywise scaling: `⁅A, B⁆` has `(a, b)` entry
`(A a a - A b b) * B a b`. -/
theorem lie_apply_of_isDiag {A : Matrix n n R} (hA : A.IsDiag) (B : Matrix n n R) (a b : n) :
    ⁅A, B⁆ a b = (A a a - A b b) * B a b := by
  classical
  rw [← hA.diagonal_diag, Ring.lie_def]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, diagonal_apply_eq, sub_mul,
    mul_comm (B a b)]

/-- Commutation with a diagonal matrix `A` in the second argument is entrywise scaling by the
reversed difference: `⁅B, A⁆` has `(a, b)` entry `(A b b - A a a) * B a b`. -/
theorem lie_apply_of_isDiag_right {A : Matrix n n R} (hA : A.IsDiag) (B : Matrix n n R) (a b : n) :
    ⁅B, A⁆ a b = (A b b - A a a) * B a b := by
  rw [← neg_sub (A a a), neg_mul, ← lie_apply_of_isDiag hA, Ring.lie_def, Ring.lie_def,
    ← neg_sub (A * B), Matrix.neg_apply]

/-- For a diagonal matrix `A`, the matrix `c Eᵢⱼ` satisfies the eigenvector equation for
commutation with `A`, with scalar the difference `A i i - A j j` of diagonal entries. -/
theorem lie_single_of_isDiag [DecidableEq n] {A : Matrix n n R} (hA : A.IsDiag) (i j : n) (c : R) :
    ⁅A, single i j c⁆ = (A i i - A j j) • single i j c := by
  ext a b
  rw [lie_apply_of_isDiag hA, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · simp

end TauCeti
