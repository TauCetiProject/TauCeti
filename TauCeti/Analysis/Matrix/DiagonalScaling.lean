/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul

/-!
# Unit diagonal scaling

For a real matrix with positive diagonal, scaling both axes by the reciprocal square roots
of the diagonal entries gives a matrix with unit diagonal.

## Main definitions

* `Matrix.unitDiagonalScaling A`: the matrix with entries `A i j / √(A i i * A j j)`.

## Main results

* `Matrix.unitDiagonalScaling_apply_self`: the diagonal entry at `i` is `1` when `0 < A i i`.
* `Matrix.unitDiagonalScaling_submatrix`: scaling commutes with taking a principal submatrix.
* `Matrix.unitDiagonalScaling_eq_diagonal_mul_mul_diagonal`: for a nonnegative diagonal the scaling
  is `S * A * S` with `S` the diagonal matrix of the reciprocals `(√(A i i))⁻¹` (with `0⁻¹ = 0`);
  for a positive diagonal `S = D⁻¹` with `D` the diagonal matrix of the square roots.
* `Matrix.dotProduct_unitDiagonalScaling_mulVec`: for a nonnegative diagonal the quadratic form of
  the scaling at `v` is that of `A` at `D⁻¹ v`.
-/

public section

noncomputable section

namespace Matrix

variable {ι : Type*}

/-- The matrix with entries `A i j / √(A i i * A j j)`. For a positive diagonal it is
`D⁻¹ A D⁻¹` with `D = diag(A)^{1/2}`; a positive diagonal entry becomes `1`. -/
def unitDiagonalScaling (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / Real.sqrt (A i i * A j j)

/-- The entries of the unit diagonal scaling. -/
@[simp]
theorem unitDiagonalScaling_apply (A : Matrix ι ι ℝ) (i j : ι) :
    unitDiagonalScaling A i j = A i j / Real.sqrt (A i i * A j j) :=
  by rw [unitDiagonalScaling, Matrix.of_apply]

/-- The unit diagonal scaling has diagonal entry `1` where `A` has a positive diagonal entry. -/
@[simp high]
theorem unitDiagonalScaling_apply_self {A : Matrix ι ι ℝ} {i : ι}
    (h : 0 < A i i) : unitDiagonalScaling A i i = 1 := by
  rw [unitDiagonalScaling_apply, Real.sqrt_mul_self h.le, div_self h.ne']

/-- Scaling commutes with reindexing rows and columns by the same map, in particular with taking a
principal submatrix. -/
@[simp]
theorem unitDiagonalScaling_submatrix {κ : Type*} (A : Matrix ι ι ℝ) (e : κ → ι) :
    (A.submatrix e e).unitDiagonalScaling = A.unitDiagonalScaling.submatrix e e := by
  ext i j
  simp only [unitDiagonalScaling_apply, submatrix_apply]

/-- For a nonnegative diagonal, the scaling is multiplication on both sides by the diagonal
matrix of reciprocal square roots, with `0⁻¹ = 0` at a zero diagonal entry. -/
theorem unitDiagonalScaling_eq_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : ∀ i, 0 ≤ A i i) :
    A.unitDiagonalScaling = diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
      diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) := by
  ext i j
  rw [unitDiagonalScaling_apply, mul_diagonal, diagonal_mul, Real.sqrt_mul (h i),
    div_eq_mul_inv, mul_inv]
  ac_rfl

/-- For a nonnegative diagonal, the quadratic form of the unit diagonal scaling at `v` is the
quadratic form of `A` at the vector `D⁻¹ v` of entries `v i / √(A i i)`. -/
theorem dotProduct_unitDiagonalScaling_mulVec [Fintype ι] (A : Matrix ι ι ℝ)
    (h : ∀ i, 0 ≤ A i i) (v : ι → ℝ) :
    v ⬝ᵥ (A.unitDiagonalScaling *ᵥ v) =
      (fun i ↦ v i / Real.sqrt (A i i)) ⬝ᵥ (A *ᵥ fun i ↦ v i / Real.sqrt (A i i)) := by
  simp only [dotProduct, mulVec, unitDiagonalScaling_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.sqrt_mul (h i), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end Matrix
