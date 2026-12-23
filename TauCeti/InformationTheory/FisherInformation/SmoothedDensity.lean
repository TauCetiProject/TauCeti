/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Relative
public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.DenoisingDiffusion.Tweedie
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
* `TauCeti.locationFisherInformation_smoothedDensity_ne_top` gives finiteness for every finite
  input measure at nonzero noise, by `TauCeti.Probability.memLp_noisyScore`.
* `TauCeti.integrable_norm_gradient_sq_div_smoothedDensity` and
  `TauCeti.integrable_gradient_smoothedDensity`: the integrand `‖∇p‖² / p` of the Fisher
  information and the gradient `∇p` are integrable.
* `TauCeti.integral_gradient_smoothedDensity`: `∫ ∇p = 0`, so the score has mean zero under the
  law of `Y`.
* `TauCeti.locationFisherInformation_smoothedDensity_pos`: in positive dimension the Fisher
  information of a nonzero finite measure is positive.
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

open MeasureTheory ProbabilityTheory TauCeti.Probability InnerProductSpace
open scoped ENNReal Gradient RealInnerProductSpace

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

/-- At any nonzero noise level, Gaussian smoothing gives finite location Fisher information
for every finite input measure and signal level, without a moment assumption. -/
theorem locationFisherInformation_smoothedDensity_ne_top [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity μ₀ c s) ≠ ⊤ := by
  -- Normalize the measure to realize the observation on a product probability space.
  let μ : FiniteMeasure (EuclideanSpace ℝ ι) := ⟨μ₀, inferInstance⟩
  let ν := (μ.normalize : Measure (EuclideanSpace ℝ ι))
  have hμ : μ₀ = μ.mass • ν := by
    simpa only [ν, μ, FiniteMeasure.toMeasure_mk, FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
      congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize
  have hp : smoothedDensity μ₀ c s = fun y ↦ (μ.mass : ℝ) * smoothedDensity ν c s y := by
    funext y
    rw [hμ, smoothedDensity_apply, integral_smul_nnreal_measure, NNReal.smul_def,
      smul_eq_mul, smoothedDensity_apply]
  rw [hp, locationFisherInformation_const_mul μ.mass.coe_nonneg]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hY := hasLaw_smoothedDensity (μ₀ := ν) (c := c) measurePreserving_fst.hasLaw
    measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id) hs
  have hS := memLp_noisyScore (μ₀ := ν) (c := c) measurePreserving_fst.hasLaw
    measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id)
    measurable_fst measurable_snd hs
  rw [locationFisherInformation_smoothedDensity_eq_lintegral_noisyScore hs,
    bind_multivariateGaussian_eq_withDensity_smoothedDensity hs,
    ← hY.lintegral_comp (by fun_prop)]
  exact (hS.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.mp hS).ne

/-- **The Fisher information of a smoothed Gaussian law.** For `X ∼ N(m, S)` with `S` positive
semidefinite and `s ≠ 0`, the observation `X + s • Z` has law `N(m, S + s² • 1)` and Fisher
information `trace (S + s² • 1)⁻¹`. -/
theorem locationFisherInformation_smoothedDensity_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (multivariateGaussian m S) 1 s) =
      ENNReal.ofReal (S + s ^ 2 • 1)⁻¹.trace := by
  set S' := S + s ^ 2 • 1
  have hS' : S'.PosDef := hS.posDef_add_smul_one (by positivity)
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
  rw [locationFisherInformation_smoothedDensity_eq_lintegral_conv hs,
    multivariateGaussian_conv_multivariateGaussian _ _ hS
      (Matrix.PosSemidef.one.smul (sq_nonneg s)), add_zero]
  simp_rw [noisyScore_multivariateGaussian m hS hs, one_pow, one_smul, eNorm_neg]
  rw [hscore, lintegral_ofReal_norm_sub_sq_multivariateGaussian hS'.inv.posSemidef]

/-- **The Fisher information of a Gaussian observation of a point.** For `μ₀ = δ_{x₀}` the
observation `c • x₀ + s • Z` has law `N(c • x₀, s² • 1)`, and its Fisher information is `n / s²`,
with `n` the dimension. This is the case `S = 0` of
`TauCeti.locationFisherInformation_smoothedDensity_multivariateGaussian`. -/
theorem locationFisherInformation_smoothedDensity_dirac (x₀ : EuclideanSpace ℝ ι) (c : ℝ)
    (hs : s ≠ 0) :
    locationFisherInformation (smoothedDensity (Measure.dirac x₀) c s) =
      ENNReal.ofReal (Fintype.card ι / s ^ 2) := by
  have hs2 : s ^ 2 ≠ 0 := by positivity
  -- The point mass `δ_{c • x₀}` observed at signal level `1` is the Gaussian `N(c • x₀, 0)`.
  have hdirac : Measure.dirac (c • x₀) = (Measure.dirac x₀).map (c • ·) :=
    (Measure.map_dirac' (by fun_prop) x₀).symm
  have hinv : (s ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = (s ^ 2)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hs2,
      one_smul])
  rw [← one_mul c, ← smoothedDensity_map_smul, ← hdirac, ← multivariateGaussian_zero_right,
    locationFisherInformation_smoothedDensity_multivariateGaussian _ Matrix.PosSemidef.zero hs,
    zero_add, hinv, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, div_eq_inv_mul]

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

/-! ### Integrability of the gradient and positivity -/

/-- The integrand `‖∇p‖² / p` of the Fisher information of the smoothed density of a finite measure
is integrable, since that Fisher information is finite. -/
theorem integrable_norm_gradient_sq_div_smoothedDensity [IsFiniteMeasure μ₀] :
    Integrable fun y ↦ ‖∇ (smoothedDensity μ₀ c s) y‖ ^ 2 / smoothedDensity μ₀ c s y := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [gradient_smoothedDensity_zero_noise]
  exact ⟨((measurable_gradient _).norm.pow_const 2 |>.div
      (measurable_smoothedDensity μ₀ c s)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦
      div_nonneg (sq_nonneg _) (smoothedDensity_nonneg μ₀ c s y))).2
      (by
        rw [← locationFisherInformation_def]
        exact lt_top_iff_ne_top.2 (locationFisherInformation_smoothedDensity_ne_top hs))⟩

/-- The gradient of the smoothed density of a finite measure is integrable: by the arithmetic and
geometric mean inequality `‖∇p‖ ≤ ‖∇p‖² / p + p`, whose right side is integrable because the
Fisher information is finite. -/
theorem integrable_gradient_smoothedDensity [IsFiniteMeasure μ₀] :
    Integrable (∇ (smoothedDensity μ₀ c s)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [gradient_smoothedDensity_zero_noise]
  rcases eq_or_ne μ₀ 0 with rfl | hμ
  · simp only [smoothedDensity_zero]
    exact (integrable_zero _ _ _).congr (.of_forall fun y ↦ by simp [gradient])
  have := NeZero.mk hμ
  refine ((integrable_norm_gradient_sq_div_smoothedDensity (μ₀ := μ₀) (c := c) (s := s)).add
    (integrable_smoothedDensity (μ₀ := μ₀) (c := c) hs)).mono'
    (measurable_gradient _).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hP : 0 < smoothedDensity μ₀ c s y := smoothedDensity_pos hs y
  simp only [Pi.add_apply]
  rw [div_add' _ _ _ hP.ne', le_div_iff₀ hP]
  nlinarith [sq_nonneg (‖∇ (smoothedDensity μ₀ c s) y‖ - smoothedDensity μ₀ c s y),
    norm_nonneg (∇ (smoothedDensity μ₀ c s) y)]

/-- **The score has mean zero:** the gradient of the smoothed density of a finite measure
integrates to `0`. -/
theorem integral_gradient_smoothedDensity [IsFiniteMeasure μ₀] :
    ∫ y, ∇ (smoothedDensity μ₀ c s) y = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [gradient_smoothedDensity_zero_noise]
  have hg := integrable_gradient_smoothedDensity (μ₀ := μ₀) (c := c) (s := s)
  refine ext_inner_right ℝ fun v ↦ ?_
  have key (y) : ⟪∇ (smoothedDensity μ₀ c s) y, v⟫ = fderiv ℝ (smoothedDensity μ₀ c s) y v := by
    rw [gradient, toDual_symm_apply]
  have key' (y) : ⟪v, ∇ (smoothedDensity μ₀ c s) y⟫ = fderiv ℝ (smoothedDensity μ₀ c s) y v :=
    (real_inner_comm _ _).trans (key y)
  rw [inner_zero_left, real_inner_comm, ← integral_inner hg]
  simp_rw [key']
  exact integral_fderiv_apply_eq_zero_of_integrable
    ((contDiff_smoothedDensity hs).differentiable (by simp)) (integrable_smoothedDensity hs)
    ((hg.inner_const v).congr (.of_forall key))

/-- In positive dimension, the smoothed density of a nonzero finite measure has positive Fisher
information: a positive density with vanishing gradient would be a positive constant, which is not
integrable on a space of infinite volume. -/
theorem locationFisherInformation_smoothedDensity_pos [Nonempty ι] [IsFiniteMeasure μ₀]
    [NeZero μ₀] (hs : s ≠ 0) :
    0 < locationFisherInformation (smoothedDensity μ₀ c s) := by
  have hp := contDiff_smoothedDensity (μ₀ := μ₀) (c := c) hs
  have hP (y) := smoothedDensity_pos (μ₀ := μ₀) (c := c) hs y
  have hcont : Continuous fun y ↦ ENNReal.ofReal
      (‖∇ (smoothedDensity μ₀ c s) y‖ ^ 2 / smoothedDensity μ₀ c s y) :=
    ENNReal.continuous_ofReal.comp (((hp.continuous_gradient (by simp)).norm.pow 2).div
      hp.continuous fun y ↦ (hP y).ne')
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [locationFisherInformation_def, lintegral_eq_zero_iff hcont.measurable,
    Continuous.ae_eq_iff_eq volume hcont (continuous_zero (M := ℝ≥0∞))] at h0
  -- The gradient vanishes everywhere, so the density is a positive constant.
  have hgrad (y) : fderiv ℝ (smoothedDensity μ₀ c s) y = 0 := by
    have hy := congrFun h0 y
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero, div_le_iff₀ (hP y), zero_mul] at hy
    rw [← gradient_eq_zero_iff, ← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hy (sq_nonneg _))
  have hint : Integrable fun _ : EuclideanSpace ℝ ι ↦ smoothedDensity μ₀ c s 0 :=
    (integrable_smoothedDensity hs).congr (.of_forall fun y ↦
      is_const_of_fderiv_eq_zero (hp.differentiable (by simp)) hgrad y 0)
  rcases integrable_const_iff.1 hint with h | h
  · exact (hP 0).ne' h
  · exact measure_ne_top (volume : Measure (EuclideanSpace ℝ ι)) Set.univ
      (measure_univ_of_isAddLeftInvariant volume)

end TauCeti
