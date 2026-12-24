/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The Gram determinant for real zeros of random linear combinations

For a linear combination of differentiable functions with random coefficients of covariance
`S`, the value and derivative at `t` have covariance matrix `Vᵀ * S * V`, where
`V = TauCeti.valueDerivMatrix φ t`. The Gram expression in the Edelman–Kostlan zero density
tests whether this pair is nondegenerate, even when `S` is singular.

## Main results

* `Matrix.IsHermitian.det_transpose_mul_mul_valueDerivMatrix` identifies the determinant
  of this block with `Matrix.zeroGram` for symmetric `S`.
* `Matrix.PosSemidef.zeroGram_nonneg` shows that the Gram expression is nonnegative for
  positive semidefinite `S`.
* `Matrix.PosSemidef.posDef_transpose_mul_mul_valueDerivMatrix_iff` characterizes positive
  definiteness of the block by strict positivity of the Gram expression for positive
  semidefinite `S`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Theorem 3.1 and equation (7), for the zero density.
-/

public section

noncomputable section

open Matrix

variable {ι : Type*}

namespace TauCeti

variable (φ : ι → ℝ → ℝ) (t : ℝ)

/-- The two columns are the values of the functions at `t` and their derivatives at `t`. -/
def valueDerivMatrix : Matrix ι (Fin 2) ℝ :=
  (Matrix.of ![fun i ↦ φ i t, fun i ↦ deriv (φ i) t])ᵀ

/-- Column zero contains the values and column one the derivatives. -/
@[simp] theorem col_valueDerivMatrix (j : Fin 2) :
    (valueDerivMatrix φ t).col j = ![fun i ↦ φ i t, fun i ↦ deriv (φ i) t] j := by
  rw [valueDerivMatrix, col_transpose, row_of]

/-- The entry in row `i` is the value or derivative of `φ i`, according to the column. -/
@[simp] theorem valueDerivMatrix_apply (i : ι) (j : Fin 2) :
    valueDerivMatrix φ t i j = ![fun k ↦ φ k t, fun k ↦ deriv (φ k) t] j i := by
  rw [← col_apply (valueDerivMatrix φ t), col_valueDerivMatrix]

end TauCeti

open TauCeti

namespace Matrix

variable [Fintype ι]

/-- The Gram expression `q(v,v) q(w,w) - q(v,w)²` for the value and derivative vectors
`v` and `w`, where `q(x,y) = x ⬝ᵥ S *ᵥ y`. -/
def zeroGram (S : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  let v := fun i ↦ φ i t
  let w := fun i ↦ deriv (φ i) t
  (v ⬝ᵥ S *ᵥ v) * (w ⬝ᵥ S *ᵥ w) - (v ⬝ᵥ S *ᵥ w) ^ 2

/-- The zero-count Gram expression in terms of the component functions. -/
theorem zeroGram_def (S : Matrix ι ι ℝ) (φ : ι → ℝ → ℝ) (t : ℝ) :
    S.zeroGram φ t =
      ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) *
        ((fun i ↦ deriv (φ i) t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (φ i) t)) -
        ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ deriv (φ i) t)) ^ 2 := (rfl)

variable {S : Matrix ι ι ℝ}

/-- For symmetric `S`, the Gram expression is the determinant of the value–derivative block. -/
theorem IsHermitian.det_transpose_mul_mul_valueDerivMatrix (hS : S.IsHermitian)
    (φ : ι → ℝ → ℝ) (t : ℝ) :
    ((valueDerivMatrix φ t)ᵀ * S * valueDerivMatrix φ t).det = S.zeroGram φ t := by
  rw [← conjTranspose_eq_transpose_of_trivial,
    (isHermitian_conjTranspose_mul_mul (valueDerivMatrix φ t) hS).det_fin_two]
  simp [↓conjTranspose_mul_mul_apply, zeroGram_def]

/-- The Gram expression is nonnegative for a positive semidefinite coefficient matrix. -/
theorem PosSemidef.zeroGram_nonneg (hS : S.PosSemidef) (φ : ι → ℝ → ℝ) (t : ℝ) :
    0 ≤ S.zeroGram φ t := by
  simpa [zeroGram_def, sub_nonneg, sq] using
    hS.normSq_star_dotProduct_mulVec_le (φ · t) (fun i ↦ deriv (φ i) t)

/-- For positive semidefinite `S`, the value–derivative block is positive definite exactly
when the Gram expression is positive. -/
@[simp]
theorem PosSemidef.posDef_transpose_mul_mul_valueDerivMatrix_iff (hS : S.PosSemidef)
    (φ : ι → ℝ → ℝ) (t : ℝ) :
    ((valueDerivMatrix φ t)ᵀ * S * valueDerivMatrix φ t).PosDef ↔ 0 < S.zeroGram φ t := by
  rw [← hS.isHermitian.det_transpose_mul_mul_valueDerivMatrix,
    ← conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h ↦ h.det_pos, fun h ↦
    (hS.conjTranspose_mul_mul_same _).posDef_iff_det_ne_zero.mpr h.ne'⟩

end Matrix
