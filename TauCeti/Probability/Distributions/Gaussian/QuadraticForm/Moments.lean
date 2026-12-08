/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Probability.Moments.Covariance

/-!
# Mean and variance of Gaussian quadratic forms

Let `X` have the multivariate Gaussian law `N(m, S)` on `ℝᵏ` with `S` positive semidefinite, and
let `Θ` be a real matrix. The centred quadratic form `(X - m)ᵀ Θ (X - m)` has mean `tr(Θ S)`
and, for symmetric `Θ`, variance `2 tr((Θ S)²)`.

The mean is the trace formula for the mean of a quadratic form of a square-integrable vector.
The variance comes from the law of the form: it is that of `∑ⱼ λⱼ Zⱼ²` with `Zⱼ` independent
standard normal variables and `λⱼ` the eigenvalues of `√S Θ √S`, so the variance is
`2 ∑ⱼ λⱼ² = 2 tr((√S Θ √S)²) = 2 tr((Θ S)²)`.

## Main results

* `TauCeti.Probability.variance_inner_toEuclideanLin_stdGaussian`: the variance `2 tr(B²)` of the
  quadratic form of a symmetric matrix `B` under the standard Gaussian law;
* `TauCeti.Probability.integral_inner_toEuclideanLin_sub_multivariateGaussian`: the mean
  `tr(Θ S)`;
* `TauCeti.Probability.variance_inner_toEuclideanLin_sub_multivariateGaussian`: the variance
  `2 tr((Θ S)²)`.

## References

* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Proposition 5.1,
  p. 153.

The variance computation is adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/Geostatistics/VariogramEstimation.lean`
(`integral_variance_sum_mul_sq_pi_gaussianReal`, `trace_sqrt_mul_mul_sqrt_and_sq`,
`moments_matheronEstimator_gaussianLaw`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix MatrixOrder

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The variance of the quadratic form `⟪u, B u⟫` of a real symmetric matrix `B` under the
standard Gaussian law is `2 tr(B²)`. -/
theorem variance_inner_toEuclideanLin_stdGaussian {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    Var[fun u ↦ ⟪u, B.toEuclideanLin u⟫; stdGaussian (EuclideanSpace ℝ ι)] =
      2 * (B ^ 2).trace := by
  rw [← variance_id_map (by fun_prop), map_inner_toEuclideanLin_stdGaussian hB,
    variance_id_map (Measurable.aemeasurable (by fun_prop)),
    variance_sum_mul_sq_pi_gaussianReal, hB.trace_pow_eq_sum_eigenvalues_pow]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Under `N(m, S)` with `S` positive semidefinite, the centred quadratic form
`⟪x - m, Θ (x - m)⟫` of a real matrix `Θ` has mean `tr(Θ S)`. -/
theorem integral_inner_toEuclideanLin_sub_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (Θ : Matrix ι ι ℝ) :
    ∫ x, ⟪x - m, Θ.toEuclideanLin (x - m)⟫ ∂multivariateGaussian m S = (Θ * S).trace := by
  have h := integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (multivariateGaussian m S) IsGaussian.memLp_two_id Θ
  rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hS] at h
  rw [← h]
  simp only [real_inner_comm]

/-- Under `N(m, S)` with `S` positive semidefinite, the centred quadratic form
`⟪x - m, Θ (x - m)⟫` of a real symmetric matrix `Θ` has variance `2 tr((Θ S)²)`. -/
theorem variance_inner_toEuclideanLin_sub_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S Θ : Matrix ι ι ℝ} (hS : S.PosSemidef) (hΘ : Θ.IsHermitian) :
    Var[fun x ↦ ⟪x - m, Θ.toEuclideanLin (x - m)⟫; multivariateGaussian m S] =
      2 * ((Θ * S) ^ 2).trace := by
  have hB := Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ
  rw [← variance_id_map (by fun_prop), map_inner_toEuclideanLin_sub_multivariateGaussian m S hB,
    variance_id_map (Measurable.aemeasurable (by fun_prop)),
    variance_sum_mul_sq_pi_gaussianReal]
  have htr := hB.trace_pow_eq_sum_eigenvalues_pow 2
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr]
  -- Cyclicity of the trace: `tr((√S Θ √S)²) = tr((Θ S)²)`.
  have hR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  generalize CFC.sqrt S = R at hR
  subst hR
  calc 2 * ((R * Θ * R) ^ 2).trace = 2 * (R * (Θ * (R * R) * Θ * R)).trace := by
        simp only [pow_two, mul_assoc]
    _ = 2 * ((Θ * (R * R)) ^ 2).trace := by
        rw [Matrix.trace_mul_comm, pow_two]
        simp only [mul_assoc]

end TauCeti.Probability
