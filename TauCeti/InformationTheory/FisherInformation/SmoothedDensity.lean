/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Basic
public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate

/-!
# The Fisher information of a law smoothed by Gaussian noise

Let `X` have law `μ₀` on `EuclideanSpace ℝ ι`, of dimension `n`, and let `Z` be a standard
Gaussian vector independent of `X`. For `s ≠ 0` the observation `Y = c • X + s • Z` has the
positive smooth density `p = TauCeti.Probability.smoothedDensity μ₀ c s`, whatever `μ₀` is, so its
location Fisher information `J(p) = ∫⁻ ‖∇p‖² / p` is always meaningful. This file computes it in
the basic cases.

* The Fisher information of `Y` is the second moment of its score
  `TauCeti.Probability.noisyScore μ₀ c s = ∇ log p` under the law of `Y`. For `c = 1` that law is
  the convolution `μ₀ ∗ N(0, s² • 1)`, the heat flow of `μ₀` at time `s²`.
* For a point mass, `Y` is Gaussian with covariance `s² • 1` and `J(p) = n / s²`. More generally,
  for `X ∼ N(m, S)` and `c = 1`, `Y ∼ N(m, S + s² • 1)` and `J(p) = trace (S + s² • 1)⁻¹`.
* Scaling `X` and the noise level `s` together by `a ≠ 0` scales `Y` by `a`, which divides the
  Fisher information by `a²`.

## Main results

* `TauCeti.locationFisherInformation_smoothedDensity_eq_lintegral_noisyScore` and
  `TauCeti.locationFisherInformation_smoothedDensity_eq_lintegral_conv`: the score form
  `J(p) = E‖∇ log p(Y)‖²`.
* `TauCeti.locationFisherInformation_smoothedDensity_dirac`: `J(p) = n / s²` for `μ₀ = δ_{x₀}`.
* `TauCeti.locationFisherInformation_smoothedDensity_multivariateGaussian`:
  `J(p) = trace (S + s² • 1)⁻¹` for `μ₀ = N(m, S)` and `c = 1`.
* `TauCeti.locationFisherInformation_smoothedDensity_map_smul`: the Fisher information of
  `c • (a • X) + (a * s) • Z` is `a⁻²` times that of `c • X + s • Z`.

## References

* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, equations (13), (14) and (16), p. 8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Gradient

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ}

/-- **The score form of the Fisher information of a noisy observation.** For a finite measure
`μ₀` and `s ≠ 0`, the Fisher information of the density of `Y = c • X + s • Z` is the second
moment of the score `∇ log p` under the law of `Y`, the mixture of the Gaussian laws
`N(c • x, s² • 1)` over `x ∼ μ₀`. -/
theorem locationFisherInformation_smoothedDensity_eq_lintegral_noisyScore [IsFiniteMeasure μ₀]
    (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity μ₀ c s) =
      ∫⁻ y, ‖noisyScore μ₀ c s y‖ₑ ^ 2
        ∂μ₀.bind fun x ↦ multivariateGaussian (c • x) (s ^ 2 • 1) := by
  rw [bind_multivariateGaussian_eq_withDensity_smoothedDensity hs,
    locationFisherInformation_eq_lintegral_gradient_log
      ((contDiff_smoothedDensity hs).differentiable (by simp))]
  simp only [noisyScore_apply]

/-- **The Fisher information along the heat flow, in score form.** For a finite measure `μ₀` and
`s ≠ 0`, the Fisher information of the density of `X + s • Z` is the second moment of its score
under the convolution `μ₀ ∗ N(0, s² • 1)`. -/
theorem locationFisherInformation_smoothedDensity_eq_lintegral_conv [IsFiniteMeasure μ₀]
    (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity μ₀ 1 s) =
      ∫⁻ y, ‖noisyScore μ₀ 1 s y‖ₑ ^ 2 ∂(μ₀ ∗ multivariateGaussian 0 (s ^ 2 • 1)) := by
  rw [locationFisherInformation_smoothedDensity_eq_lintegral_noisyScore hs,
    bind_multivariateGaussian_eq_withDensity_smoothedDensity hs,
    conv_multivariateGaussian_eq_withDensity_smoothedDensity hs]

/-- **The Fisher information of a Gaussian observation of a point.** For `μ₀ = δ_{x₀}` the
observation `c • x₀ + s • Z` has law `N(c • x₀, s² • 1)`, and its Fisher information is `n / s²`,
with `n` the dimension. -/
theorem locationFisherInformation_smoothedDensity_dirac (x₀ : EuclideanSpace ℝ ι) (c : ℝ)
    (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (Measure.dirac x₀) c s) =
      ENNReal.ofReal (Fintype.card ι / s ^ 2) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hlaw : (volume.withDensity fun y ↦
      ENNReal.ofReal (smoothedDensity (Measure.dirac x₀) c s y)) =
        multivariateGaussian (c • x₀) (s ^ 2 • 1) := by
    simp_rw [smoothedDensity_dirac]
    exact (multivariateGaussian_smul_one_eq_withDensity_sub hs2 _).symm
  have hscore (y : EuclideanSpace ℝ ι) :
      ‖∇ (fun y ↦ Real.log (smoothedDensity (Measure.dirac x₀) c s y)) y‖ₑ ^ 2 =
        ENNReal.ofReal ((s ^ 2)⁻¹ ^ 2 * ‖y - c • x₀‖ ^ 2) := by
    rw [← noisyScore_apply, noisyScore_dirac x₀ hs, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, norm_neg, norm_inv,
      Real.norm_of_nonneg hs2.le, mul_pow]
  have hint : Integrable (fun y ↦ (s ^ 2)⁻¹ ^ 2 * ‖y - c • x₀‖ ^ 2)
      (multivariateGaussian (c • x₀) (s ^ 2 • 1)) :=
    ((memLp_two_iff_integrable_sq_norm (by fun_prop)).1
      (IsGaussian.memLp_two_id.sub (memLp_const (c • x₀)))).const_mul _
  rw [locationFisherInformation_eq_lintegral_gradient_log
      ((contDiff_smoothedDensity hs).differentiable (by simp)), hlaw]
  simp_rw [hscore]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    integral_const_mul, integral_norm_sub_sq_multivariateGaussian
      (Matrix.PosSemidef.one.smul hs2.le), Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  congr 1
  field_simp

/-- **The Fisher information of a smoothed Gaussian law.** For `X ∼ N(m, S)` with `S` positive
semidefinite and `s ≠ 0`, the observation `X + s • Z` has law `N(m, S + s² • 1)` and Fisher
information `trace (S + s² • 1)⁻¹`. -/
theorem locationFisherInformation_smoothedDensity_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (multivariateGaussian m S) 1 s) =
      ENNReal.ofReal (S + s ^ 2 • 1)⁻¹.trace := by
  set S' := S + s ^ 2 • 1
  have hS' : S'.PosDef := Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul (by positivity))
  set A := S'⁻¹
  have hA : A.transpose = A := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hS'.isHermitian.eq]
  -- The score `-A (Y - m)` of `Y ∼ N(m, S')` has law `N(0, A S' Aᵀ) = N(0, A)`.
  have hmap : (multivariateGaussian m S').map (fun x ↦ A.toEuclideanLin x + -A.toEuclideanLin m) =
      multivariateGaussian 0 A := by
    rw [map_affine_multivariateGaussian m hS'.posSemidef, add_neg_cancel, hA, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hS'.det_pos.ne'.isUnit, Matrix.mul_one]
  have hL : Measurable fun x ↦ A.toEuclideanLin x + -A.toEuclideanLin m :=
    (LinearMap.continuous_of_finiteDimensional _).measurable.add_const _
  have hscore : ∫⁻ y, ‖A.toEuclideanLin (y - m)‖ₑ ^ 2 ∂multivariateGaussian m S' =
      ∫⁻ z, ENNReal.ofReal (‖z - 0‖ ^ 2) ∂multivariateGaussian 0 A := by
    rw [← hmap, lintegral_map (by fun_prop) hL]
    simp only [map_sub, sub_zero, ← sub_eq_add_neg, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  have hint : Integrable (fun z ↦ ‖z - 0‖ ^ 2) (multivariateGaussian (0 : EuclideanSpace ℝ ι) A) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1
      (IsGaussian.memLp_two_id.sub (memLp_const 0))
  rw [locationFisherInformation_smoothedDensity_eq_lintegral_conv hs,
    multivariateGaussian_conv_multivariateGaussian _ _ hS
      (Matrix.PosSemidef.one.smul (sq_nonneg s)), add_zero]
  simp_rw [noisyScore_multivariateGaussian m hS hs, eNorm_neg]
  rw [hscore, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    integral_norm_sub_sq_multivariateGaussian hS'.inv.posSemidef]

/-- **Scaling of the Fisher information of a noisy observation.** For `a ≠ 0` and `s ≠ 0`, the
observation `c • (a • X) + (a * s) • Z` is `a` times `c • X + s • Z`, and its Fisher information
is `a⁻²` times that of `c • X + s • Z`. No assumption on `μ₀` is needed. -/
theorem locationFisherInformation_smoothedDensity_map_smul (μ₀ : Measure (EuclideanSpace ℝ ι))
    {a : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (μ₀.map (a • ·)) c (a * s)) =
      ENNReal.ofReal (a ^ 2)⁻¹ * locationFisherInformation (smoothedDensity μ₀ c s) := by
  have h : smoothedDensity (μ₀.map (a • ·)) c (a * s) =
      fun y ↦ |a|⁻¹ ^ Fintype.card ι * smoothedDensity μ₀ c s (a⁻¹ • y) := by
    funext y
    rw [smoothedDensity_map_smul, mul_comm c a, smoothedDensity_mul_mul ha hs]
  rw [h, locationFisherInformation_const_mul (by positivity),
    locationFisherInformation_comp_smul _ a⁻¹, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), finrank_euclideanSpace]
  congr 2
  simp only [inv_pow, inv_inv, abs_pow]
  field_simp

end TauCeti
