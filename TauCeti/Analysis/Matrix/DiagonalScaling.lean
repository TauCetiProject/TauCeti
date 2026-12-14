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
-/

public section

noncomputable section

namespace Matrix

variable {ι : Type*}

/-- The scaled matrix `H = D⁻¹ A D⁻¹`, `D = diag(A)^{1/2}`, of a matrix with positive
diagonal. -/
def unitDiagonalScaling (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ A i j / Real.sqrt (A i i * A j j)

/-- The entries of the unit diagonal scaling. -/
@[simp]
theorem unitDiagonalScaling_apply (A : Matrix ι ι ℝ) (i j : ι) :
    unitDiagonalScaling A i j = A i j / Real.sqrt (A i i * A j j) :=
  by rw [unitDiagonalScaling, Matrix.of_apply]

/-- The unit diagonal scaling has unit diagonal where `A` has a positive diagonal entry. -/
@[simp high]
theorem unitDiagonalScaling_apply_self {A : Matrix ι ι ℝ} {i : ι}
    (h : 0 < A i i) : unitDiagonalScaling A i i = 1 := by
  rw [unitDiagonalScaling_apply, Real.sqrt_mul_self h.le, div_self h.ne']

/-- For a positive diagonal, the scaling is multiplication on both sides by the diagonal
matrix of reciprocal square roots. -/
theorem unitDiagonalScaling_eq_diagonal_mul_mul_diagonal [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : ∀ i, 0 < A i i) :
    A.unitDiagonalScaling = diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
      diagonal (fun i ↦ (Real.sqrt (A i i))⁻¹) := by
  ext i j
  rw [unitDiagonalScaling_apply, mul_diagonal, diagonal_mul, Real.sqrt_mul (h i).le,
    div_eq_mul_inv, mul_inv]
  ac_rfl

end Matrix
