/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian sampling from a precision matrix

`TauCeti.Probability.hasLaw_cholesky_sample` uses `TauCeti.cholesky_mul_transpose` and
`TauCeti.Probability.map_affine_multivariateGaussian` to sample with covariance equal to the inverse
of a positive-definite precision matrix.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

/-- If `Z` has the standard Gaussian law, applying the inverse transpose of the lower Cholesky
factor of the precision `Q` and adding `μ` gives the Gaussian law with mean `μ` and covariance
`Q.val⁻¹`. -/
theorem hasLaw_cholesky_sample {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (Q : PosDefMatrix n) (μ : EuclideanSpace ℝ (Fin n))
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ μ + ((cholesky Q).valᵀ⁻¹).toEuclideanLin (Z ω))
      (multivariateGaussian μ Q.val⁻¹) P := by
  have hcov := cholesky_inv_transpose_mul_transpose_inv Q
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun z ↦ ((cholesky Q).valᵀ⁻¹).toEuclideanLin z + μ) =
        multivariateGaussian μ Q.val⁻¹ := by
    rw [← multivariateGaussian_zero_one,
      map_affine_multivariateGaussian 0 Matrix.PosSemidef.one]
    simp only [map_zero, zero_add, Matrix.mul_one, hcov]
  have hs : HasLaw (fun z ↦ ((cholesky Q).valᵀ⁻¹).toEuclideanLin z + μ)
      (multivariateGaussian μ Q.val⁻¹) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← hmap]
    exact hasLaw_map (by fun_prop)
  simpa only [add_comm] using hs.fun_comp hZ

end TauCeti.Probability
