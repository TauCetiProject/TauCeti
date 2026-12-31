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
import TauCeti.Probability.Moments.Covariance.Basic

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
  `2 tr((Θ S)²)`;
* `TauCeti.Probability.integral_clm_apply_sub_multivariateGaussian`: the mean
  `∑ᵢⱼ Sᵢⱼ T(eᵢ, eⱼ)` of `T (X - m) (X - m)`, for a continuous bilinear form `T`.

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
    ← map_inner_toEuclideanLin_stdGaussian hB,
    variance_id_map (Measurable.aemeasurable (by fun_prop)),
    variance_inner_toEuclideanLin_stdGaussian hB, pow_two, pow_two,
    hS.trace_sqrt_mul_mul_sqrt_mul_self Θ, Matrix.mul_assoc]

/-- Under `N(m, S)` with `S` positive semidefinite, the centred quadratic form `T (x - m) (x - m)`
of a continuous bilinear form `T` has mean `∑ᵢⱼ Sᵢⱼ T(eᵢ, eⱼ)`. -/
theorem integral_clm_apply_sub_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    ∫ x, T (x - m) (x - m) ∂multivariateGaussian m S =
      ∑ i, ∑ j, S i j * T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let Θ : Matrix ι ι ℝ :=
    .of fun i j ↦ T (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hΘ (x : EuclideanSpace ℝ ι) : T x x = ⟪x, Θ.toEuclideanLin x⟫ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
    simp [Θ, PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
  simp_rw [hΘ]
  rw [integral_inner_toEuclideanLin_sub_multivariateGaussian m hS, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Θ, Matrix.of_apply]

end TauCeti.Probability
