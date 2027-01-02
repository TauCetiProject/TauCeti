/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel

/-!
# Increments of positive semidefinite matrices

The quadratic form of a matrix `A` at the difference of two standard basis vectors is the increment
`A i i + A j j - (A i j + A j i)`. If `A` is positive semidefinite, it is nonnegative. For a real
covariance matrix it is the variance of the difference of two coordinates.

## Main results

* `Matrix.PosSemidef.add_sub_add_apply_nonneg`: the increment of a positive semidefinite matrix is
  nonnegative.
* `Matrix.PosSemidef.add_sub_two_mul_apply_nonneg`: over a ring with trivial star, such as `ℝ`, the
  increment is `A i i + A j j - 2 * A i j`.
-/

public section

namespace Matrix.PosSemidef

variable {n R : Type*} [Ring R] [PartialOrder R] [StarRing R] {A : Matrix n n R}

/-- The increments `A i i + A j j - (A i j + A j i)` of a positive semidefinite matrix are
nonnegative. The index type need not be finite. -/
theorem add_sub_add_apply_nonneg (hA : A.PosSemidef) (i j : n) :
    0 ≤ A i i + A j j - (A i j + A j i) := by
  -- This is the quadratic form of the principal submatrix on `i`, `j` at the vector `(1, -1)`.
  have h := (hA.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, -1]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply, Pi.star_apply, cons_val_zero,
    cons_val_one, star_one, star_neg, one_mul, mul_one, neg_mul, mul_neg] at h
  convert h using 1
  abel

/-- Over a ring with trivial star, such as `ℝ`, the increments `A i i + A j j - 2 * A i j` of a
positive semidefinite matrix are nonnegative. -/
theorem add_sub_two_mul_apply_nonneg [TrivialStar R] (hA : A.PosSemidef) (i j : n) :
    0 ≤ A i i + A j j - 2 * A i j := by
  have hsymm : A j i = A i j := by simpa using hA.isHermitian.apply i j
  simpa only [hsymm, ← two_mul] using hA.add_sub_add_apply_nonneg i j

end Matrix.PosSemidef
