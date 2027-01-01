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

* `Matrix.IsDiag.lie_eq_zero`: two diagonal matrices have vanishing commutator.
* `Matrix.IsDiag.lie_apply`: commutation with a diagonal matrix `A` is entrywise scaling, by
  `A a a - A b b` in the `(a, b)` entry; `Matrix.IsDiag.lie_apply_right` is the version for
  `⁅B, A⁆`.
* `Matrix.IsDiag.lie_single`: for diagonal `A`, every multiple of the matrix unit `Eᵢⱼ`
  satisfies the eigenvector equation of `ad A` with scalar the difference `A i i - A j j`.
-/

public section

namespace Matrix.IsDiag

variable {R : Type*} [NonUnitalNonAssocCommRing R] {n : Type*} [Fintype n]

/-- Two diagonal matrices commute, so their commutator vanishes. -/
theorem lie_eq_zero {A B : Matrix n n R} (hA : A.IsDiag) (hB : B.IsDiag) :
    ⁅A, B⁆ = 0 := by
  classical
  rw [← hA.diagonal_diag, ← hB.diagonal_diag]
  exact (commute_diagonal _ _).lie_eq

/-- Commutation with a diagonal matrix `A` is entrywise scaling: `⁅A, B⁆` has `(a, b)` entry
`(A a a - A b b) * B a b`. -/
theorem lie_apply {A : Matrix n n R} (hA : A.IsDiag) (B : Matrix n n R) (a b : n) :
    ⁅A, B⁆ a b = (A a a - A b b) * B a b := by
  classical
  rw [← hA.diagonal_diag, Ring.lie_def]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, diagonal_apply_eq, sub_mul,
    mul_comm (B a b)]

/-- Commutation with a diagonal matrix `A` in the second argument is entrywise scaling by the
reversed difference: `⁅B, A⁆` has `(a, b)` entry `(A b b - A a a) * B a b`. -/
theorem lie_apply_right {A : Matrix n n R} (hA : A.IsDiag) (B : Matrix n n R) (a b : n) :
    ⁅B, A⁆ a b = (A b b - A a a) * B a b := by
  rw [← neg_sub (A a a), neg_mul, ← hA.lie_apply, Ring.lie_def, Ring.lie_def,
    ← neg_sub (A * B), Matrix.neg_apply]

/-- For a diagonal matrix `A`, the matrix `c Eᵢⱼ` satisfies the eigenvector equation for
commutation with `A`, with scalar the difference `A i i - A j j` of diagonal entries. -/
theorem lie_single [DecidableEq n] {A : Matrix n n R} (hA : A.IsDiag) (i j : n) (c : R) :
    ⁅A, single i j c⁆ = (A i i - A j j) • single i j c := by
  ext a b
  rw [hA.lie_apply, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · rw [h.1, h.2]
  · simp

end Matrix.IsDiag
