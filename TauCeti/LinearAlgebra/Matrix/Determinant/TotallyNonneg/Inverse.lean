/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic

/-!
# The checkerboard sign pattern of the inverse of a totally nonnegative matrix

The entry `(i, j)` of the adjugate of a square matrix `A` of order `n + 1` is
`(-1) ^ (i + j)` times the minor of `A` obtained by deleting row `j` and column `i`
(`Matrix.adjugate_fin_succ_eq_det_submatrix`). When `A` is totally nonnegative that minor is
nonnegative, so the entries of the adjugate alternate in sign along every row and every column:
`0 ≤ (-1) ^ (i + j) * adjugate A i j`. By Cramer's rule `A⁻¹ = (det A)⁻¹ • adjugate A` with
`0 ≤ det A`, so the inverse has the same checkerboard sign pattern. A singular matrix has inverse
`0` in Mathlib, for which the statement holds trivially, so no invertibility hypothesis is needed.

This is the sign pattern of the inverse of a nonsingular B-spline collocation matrix
(`TauCeti.neg_one_pow_mul_inv_bSpline_collocation_nonneg`).

## Main results

* `Matrix.IsTotallyNonneg.neg_one_pow_mul_adjugate_nonneg`: the adjugate of a totally nonnegative
  matrix has the checkerboard sign pattern.
* `Matrix.IsTotallyNonneg.neg_one_pow_mul_inv_nonneg`: so has its inverse.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5, p. 165.
-/

public section

namespace Matrix

variable {R : Type*} {n : ℕ}

/-- **The adjugate of a totally nonnegative matrix has the checkerboard sign pattern.** For a
totally nonnegative square matrix `A` indexed by `Fin n`, `0 ≤ (-1) ^ (i + j) * adjugate A i j`:
the cofactors of `A` alternate in sign along every row and every column. -/
theorem IsTotallyNonneg.neg_one_pow_mul_adjugate_nonneg [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (i j : Fin n) :
    0 ≤ (-1) ^ ((i : ℕ) + j) * adjugate A i j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [adjugate_fin_succ_eq_det_submatrix, ← mul_assoc, ← pow_add, add_comm (j : ℕ),
      (Even.add_self _).neg_one_pow, one_mul]
    exact (hA.submatrix (Fin.strictMono_succAbove j) (Fin.strictMono_succAbove i)).det_nonneg

/-- **The inverse of a totally nonnegative matrix has the checkerboard sign pattern.** For a
totally nonnegative square matrix `A` indexed by `Fin n` over a linearly ordered commutative ring,
`0 ≤ (-1) ^ (i + j) * A⁻¹ i j`: the entries of `A⁻¹` alternate in sign along every row and every
column. When `A` is singular, `A⁻¹ = 0` and the statement is trivial. -/
theorem IsTotallyNonneg.neg_one_pow_mul_inv_nonneg [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg)
    (i j : Fin n) :
    0 ≤ (-1) ^ ((i : ℕ) + j) * A⁻¹ i j := by
  have hdet : 0 ≤ Ring.inverse A.det := by
    by_cases h : IsUnit A.det
    · -- A negative inverse of `det A ≥ 0` would give `1 = det A * (det A)⁻¹ ≤ 0`, so `1 = 0`.
      refine le_of_not_gt fun hlt ↦ hlt.ne ?_
      have h1 : (1 : R) = 0 := le_antisymm
        (Ring.mul_inverse_cancel _ h ▸ mul_nonpos_of_nonneg_of_nonpos hA.det_nonneg hlt.le)
        zero_le_one
      simpa using congrArg (· * Ring.inverse A.det) h1
    · rw [Ring.inverse_non_unit _ h]
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_nonneg hdet (hA.neg_one_pow_mul_adjugate_nonneg i j)

end Matrix
