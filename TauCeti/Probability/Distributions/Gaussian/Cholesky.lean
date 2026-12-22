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

`ProbabilityTheory.HasLaw.add_inv_transpose_multivariateGaussian` shows that if `Z` is standard
multivariate Gaussian and `Q = L * Lᵀ`, then `μ + L⁻ᵀ Z` has mean `μ` and covariance `Q⁻¹`.
`ProbabilityTheory.HasLaw.add_inv_transpose_cholesky_multivariateGaussian` specializes this to
the lower Cholesky factor of a positive-definite precision matrix. In Gaussian Markov random
field sampling, one can solve a triangular system with this factor without forming `Q⁻¹`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*,
  Chapman & Hall/CRC, 2005, Algorithm 2.4 and the covariance calculation on p. 34.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

/-- If `Z` is standard multivariate Gaussian and `L * Lᵀ = Q`, applying the inverse transpose
of `L` and adding `μ` gives the multivariate Gaussian law with mean `μ` and covariance `Q⁻¹`.
No invertibility hypothesis is required for the identity with the matrix nonsingular inverse. -/
theorem HasLaw.add_inv_transpose_multivariateGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    {L Q : Matrix ι ι ℝ} (hL : L * Lᵀ = Q) (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ μ + (Lᵀ⁻¹).toEuclideanLin (Z ω)) (multivariateGaussian μ Q⁻¹) P := by
  have hcov : Lᵀ⁻¹ * (Lᵀ⁻¹)ᵀ = Q⁻¹ := by
    rw [← hL, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hZ' : HasLaw Z (multivariateGaussian 0 1) P := by
    rwa [multivariateGaussian_zero_one]
  simpa only [map_zero, zero_add, add_zero, Matrix.mul_one, hcov, add_comm] using
    hZ'.affine_multivariateGaussian Matrix.PosSemidef.one (Lᵀ⁻¹) μ

/-- For a positive-definite precision matrix `Q`, applying the inverse transpose of its
lower Cholesky factor to a standard multivariate Gaussian `Z` and adding `μ` gives the law
`multivariateGaussian μ Q.val⁻¹` (Rue–Held, Algorithm 2.4). -/
theorem HasLaw.add_inv_transpose_cholesky_multivariateGaussian {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P) (Q : TauCeti.PosDefMatrix n)
    (μ : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun ω ↦ μ + ((TauCeti.cholesky Q).valᵀ⁻¹).toEuclideanLin (Z ω))
      (multivariateGaussian μ Q.val⁻¹) P :=
  hZ.add_inv_transpose_multivariateGaussian (TauCeti.cholesky_mul_transpose Q) μ

end ProbabilityTheory
