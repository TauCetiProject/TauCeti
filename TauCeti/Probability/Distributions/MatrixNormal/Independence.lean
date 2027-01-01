/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.MatrixNormal.Transport

/-!
# Independent linear images of a matrix normal matrix

Let `X` be a matrix normal matrix with row covariance `U` and column covariance `V`. The entries
`(i, j)` of `A * X * B` and `(k, l)` of `C * X * D` have covariance
`(A * U * Cᵀ) i k * (Bᵀ * V * D) j l`, and the two images are jointly Gaussian. Hence they are
independent exactly when `A * U * Cᵀ = 0` or `Bᵀ * V * D = 0`. For a matrix `X` with independent
standard normal entries, this says that `A * X` and `C * X` are independent as soon as the rows of
`A` are orthogonal to the rows of `C`.

## Main results

* `Matrix.indepFun_mul_mul_matrixNormalMeasure_iff`: `A * X * B` and `C * X * D` are
  independent if and only if `A * U * Cᵀ = 0` or `Bᵀ * V * D = 0`.

## References

* A. K. Gupta and D. K. Nagar, *Matrix Variate Distributions*, Chapman & Hall/CRC, 2000,
  chapter 2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix

namespace TauCeti.Probability

variable {ι κ ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Finite ι₁] [Finite κ₁] [Finite ι₂] [Finite κ₂]

/-- **Independent linear images of a matrix normal matrix.** If `X` is matrix normal with positive
semidefinite row covariance `U` and column covariance `V`, then `A * X * B` and `C * X * D` are
independent if and only if `A * U * Cᵀ = 0` or `Bᵀ * V * D = 0`. -/
theorem _root_.Matrix.indepFun_mul_mul_matrixNormalMeasure_iff (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ}
    {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) (A : Matrix ι₁ ι ℝ)
    (B : Matrix κ κ₁ ℝ) (C : Matrix ι₂ ι ℝ) (D : Matrix κ κ₂ ℝ) :
    IndepFun (fun X ↦ A * X * B) (fun X ↦ C * X * D) (matrixNormalMeasure M U V) ↔
      A * U * Cᵀ = 0 ∨ Bᵀ * V * D = 0 := by
  have hlaw : HasLaw (fun X : Matrix ι κ ℝ ↦ WithLp.toLp 2 X.vec)
      (multivariateGaussian (WithLp.toLp 2 M.vec) (V ⊗ₖ U)) (matrixNormalMeasure M U V) :=
    HasLaw.id.matrixNormal_vec hU hV
  have hAB (X : Matrix ι κ ℝ) : (Bᵀ ⊗ₖ A).toEuclideanLin (WithLp.toLp 2 X.vec) =
      matrixVecMeasurableEquiv 2 (A * X * B) := by
    simpa using (A.matrixVecMeasurableEquiv_mul_mul_add B 0 X 2).symm
  have hCD (X : Matrix ι κ ℝ) : (Dᵀ ⊗ₖ C).toEuclideanLin (WithLp.toLp 2 X.vec) =
      matrixVecMeasurableEquiv 2 (C * X * D) := by
    simpa using (C.matrixVecMeasurableEquiv_mul_mul_add D 0 X 2).symm
  have hcross : (Bᵀ ⊗ₖ A) * (V ⊗ₖ U) * (Dᵀ ⊗ₖ C)ᵀ = (Bᵀ * V * D) ⊗ₖ (A * U * Cᵀ) := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
  rw [or_comm, ← Matrix.kronecker_eq_zero_iff, ← hcross,
    ← indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    (hV.kronecker hU) hlaw]
  simp only [hAB, hCD]
  refine ⟨fun h ↦ h.comp (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _), fun h ↦ ?_⟩
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using
    h.comp (matrixVecMeasurableEquiv 2).symm.measurable
      (matrixVecMeasurableEquiv 2).symm.measurable

end TauCeti.Probability
