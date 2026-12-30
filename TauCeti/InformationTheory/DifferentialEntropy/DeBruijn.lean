/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DifferentialEntropy.Basic
public import TauCeti.InformationTheory.FisherInformation.Laplacian
public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.FisherInformation.SmoothedDensity
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.ScoreBasedDiffusion.FokkerPlanck

/-!
# De Bruijn's identity

For a law `μ` with a finite second moment, let `p_t` be the density of `X + √t Z` for
`X ∼ μ` and independent standard Gaussian noise `Z`. At every `t > 0` the derivative of
the differential entropy is half the location Fisher information of `p_t`
(`TauCeti.hasDerivAt_differentialEntropy_conv`). This relates the two quantities even
when the initial law is singular. Since that Fisher information is positive in positive
dimension, the entropy is strictly increasing along the heat flow
(`TauCeti.strictMonoOn_differentialEntropy_conv`).

The heat equation `TauCeti.Probability.hasDerivAt_smoothedDensity_noisePath` gives
`∂ₜ(p_t log p_t) = (log p_t + 1) Δp_t / 2`. Near any positive time the absolute value of
the right side is bounded by a quadratic weight times a fixed, more widely smoothed density.
The second moment makes this bound integrable. The spatial integration step is
`TauCeti.locationFisherInformation_eq_neg_integral_mul_laplacian`.

## References

* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, equation (41b) and proof of Lemma 4,
  crediting A. R. Barron for differentiability under the second moment assumption.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability Filter
open scoped Laplacian Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [IsFiniteMeasure μ] {s t : ℝ}

/-- The quadratic weight used to dominate the entropy integrand and its time derivative
is integrable against any positive-variance smoothing of the initial law. -/
private theorem integrable_smoothedDensity_mul_add_norm_sq_div (hμ : MemLp id 2 μ)
    (hs : s ≠ 0) (A D : ℝ) :
    Integrable fun y ↦ smoothedDensity μ 1 s y * (A + ‖y‖ ^ 2 / D) := by
  have hm : Integrable (fun y ↦ ‖y‖ ^ 2) (μ ∗ multivariateGaussian 0 (s ^ 2 • 1)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
      (Measure.memLp_id_conv hμ IsGaussian.memLp_two_id)
  have hi := (integrable_const A).add (hm.div_const D)
  rw [conv_multivariateGaussian_eq_withDensity_smoothedDensity hs,
    MeasureTheory.integrable_withDensity_ofReal_iff
      (measurable_smoothedDensity μ 1 s).aemeasurable (.of_forall (smoothedDensity_nonneg μ 1 s))]
    at hi
  simpa only [smul_eq_mul, Pi.add_apply] using hi

/-- The entropy integrand of a Gaussian smoothing is integrable under a second moment
assumption on the initial law. -/
theorem integrable_smoothedDensity_mul_log (hμ : MemLp id 2 μ) (s : ℝ) :
    Integrable fun y ↦ smoothedDensity μ 1 s y * log (smoothedDensity μ 1 s y) := by
  by_cases hs : s = 0
  · subst s
    cases isEmpty_or_nonempty ι with
    | inl h => simp only [smoothedDensity_of_isEmpty]; exact integrable_const _
    | inr h => simp
  obtain ⟨A, hA⟩ := exists_abs_log_smoothedDensity_le μ 1 hs
  have hm := measurable_smoothedDensity μ 1 s
  refine (integrable_smoothedDensity_mul_add_norm_sq_div hμ hs A (s ^ 2 / 2)).mono'
    (hm.mul hm.log).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothedDensity_nonneg μ 1 s y)]
  exact mul_le_mul_of_nonneg_left (hA (half_lt_self (sq_pos_of_ne_zero hs)) (by nlinarith) y)
    (smoothedDensity_nonneg μ 1 s y)

/-- The entropy of the law smoothed at variance `t > 0` is finite and given by the
ordinary integral of `-p_t log p_t`. -/
theorem differentialEntropy_conv_multivariateGaussian (hμ : MemLp id 2 μ) (ht : 0 < t) :
    differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1)) =
      ((-(∫ y, smoothedDensity μ 1 √t y * log (smoothedDensity μ 1 √t y)) : ℝ) : EReal) := by
  have hs := (sqrt_pos.mpr ht).ne'
  have he := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ) hs
  rw [sq_sqrt ht.le] at he
  simp_rw [← ENNReal.ofNNReal_toNNReal] at he
  rw [differentialEntropy_eq_neg_boltzmannEntropy, he, boltzmannEntropy_withDensity
    (measurable_smoothedDensity μ 1 √t).real_toNNReal.aemeasurable]
  simp_rw [Real.coe_toNNReal _ (smoothedDensity_nonneg μ 1 √t _)]
  rw [potentialEnergy_of_integrable (integrable_smoothedDensity_mul_log hμ √t), EReal.coe_neg]

/-- A single integrable bound for the time derivatives of the entropy integrand on a
neighborhood of `t`. The broader Gaussian in the Laplacian estimate has variance `4t`. -/
private theorem exists_integrable_bound_mul_log_deriv (hμ : MemLp id 2 μ) (ht : 0 < t) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, Integrable g ∧ ∀ y, ∀ u ∈ Set.Ioo (t / 2) (2 * t),
      ‖(log (smoothedDensity μ 1 √u y) + 1) * Δ (smoothedDensity μ 1 √u) y / 2‖ ≤ g y := by
  have hs := (sqrt_pos.mpr ht).ne'
  obtain ⟨A, hA⟩ := exists_abs_log_smoothedDensity_le μ 1 hs
  obtain ⟨B, _, hB⟩ := exists_abs_laplacian_smoothedDensity_le (ι := ι) hs
  refine ⟨_, ((integrable_smoothedDensity_mul_add_norm_sq_div hμ
    (mul_ne_zero two_ne_zero hs) (A + 1) (√t ^ 2 / 2)).const_mul B).div_const 2,
    fun y u hu ↦ ?_⟩
  have hu₀ := (half_pos ht).trans hu.1
  have h₁ : √t ^ 2 / 2 < √u ^ 2 := by simpa only [sq_sqrt ht.le, sq_sqrt hu₀.le] using hu.1
  have h₂ : √u ^ 2 ≤ 2 * √t ^ 2 := by simpa only [sq_sqrt ht.le, sq_sqrt hu₀.le] using hu.2.le
  have hlog : |log (smoothedDensity μ 1 √u y) + 1| ≤ A + 1 + ‖y‖ ^ 2 / (√t ^ 2 / 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, add_right_comm A]
    exact add_le_add_left (hA h₁ h₂ y) _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul]
  have hΔ := hB μ (c := 1) h₁ h₂ y
  have hnonneg := (abs_nonneg _).trans hΔ
  grw [hΔ, hlog]
  exact le_of_eq (by ac_rfl)

/-- The spatial Fisher identity for the smoothed density at a fixed positive variance. -/
private theorem locationFisherInformation_smoothedDensity_eq_neg_integral_mul_laplacian
    [NeZero μ] (hμ : MemLp id 2 μ) (ht : 0 < t) :
    (locationFisherInformation (smoothedDensity μ 1 √t) : EReal) =
      ((-(∫ y, (log (smoothedDensity μ 1 √t y) + 1) *
        Δ (smoothedDensity μ 1 √t) y) : ℝ) : EReal) := by
  have hs := (sqrt_pos.mpr ht).ne'
  have hc : ContDiff ℝ 2 (smoothedDensity μ 1 √t) := (contDiff_smoothedDensity hs).of_le (by simp)
  apply locationFisherInformation_eq_neg_integral_mul_laplacian hc (smoothedDensity_pos hs)
    (integrable_smoothedDensity_mul_log hμ √t)
  obtain ⟨g, hg, hbound⟩ := exists_integrable_bound_mul_log_deriv hμ ht
  have hm := measurable_smoothedDensity μ 1 √t
  have hm' := ((hm.log.add_const 1).mul hc.continuous_laplacian.measurable).div_const 2
  have hi := hg.mono' hm'.aestronglyMeasurable
    (.of_forall fun y ↦ hbound y t ⟨half_lt_self ht, by linarith⟩)
  simpa only [Pi.mul_apply, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hi.mul_const 2

/-- Differentiate the integral of `p log p` along the heat flow. -/
private theorem hasDerivAt_integral_smoothedDensity_mul_log [NeZero μ] (hμ : MemLp id 2 μ)
    (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ ∫ y, smoothedDensity μ 1 √u y * log (smoothedDensity μ 1 √u y))
      ((∫ y, (log (smoothedDensity μ 1 √t y) + 1) * Δ (smoothedDensity μ 1 √t) y) / 2) t := by
  let p := fun u : ℝ ↦ smoothedDensity μ 1 √u
  have hs := (sqrt_pos.mpr ht).ne'
  obtain ⟨g, hg, hbound⟩ := exists_integrable_bound_mul_log_deriv hμ ht
  have hc : ContDiff ℝ 2 (p t) := (contDiff_smoothedDensity hs).of_le (by simp)
  have hm (u : ℝ) : Measurable (p u) := measurable_smoothedDensity _ _ _
  have hdiff (y) (u : ℝ) (hu : u ∈ Set.Ioo (t / 2) (2 * t)) :
      HasDerivAt (fun v ↦ p v y * log (p v y)) ((log (p u y) + 1) * Δ (p u) y / 2) u := by
    have hu₀ := (half_pos ht).trans hu.1
    have hsu := (sqrt_pos.mpr hu₀).ne'
    have hd := hasDerivAt_smoothedDensity_noisePath (μ₀ := μ) 1 (hasDerivAt_sqrt hu₀.ne') hsu y
    refine ((hasDerivAt_mul_log (smoothedDensity_pos hsu y).ne').comp u hd).congr_deriv ?_
    unfold p
    field_simp
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y ↦ p u y * log (p u y))
    (F' := fun u y ↦ (log (p u y) + 1) * Δ (p u) y / 2)
    (Ioo_mem_nhds (half_lt_self ht) (by linarith : t < 2 * t))
    (.of_forall fun u ↦ ((hm u).mul (hm u).log).aestronglyMeasurable)
    (integrable_smoothedDensity_mul_log hμ √t)
    ((((hm t).log.add_const 1).mul hc.continuous_laplacian.measurable).div_const 2
      |>.aestronglyMeasurable)
    (.of_forall hbound) hg (.of_forall hdiff)
  rwa [integral_div] at hd

/-- **De Bruijn's identity.** For any finite measure with a finite second moment, the
differential entropy after convolution with a centered Gaussian of covariance `t • 1`
has derivative half the location Fisher information of the smoothed density at every
positive variance `t`. In particular the initial measure need not have a density. -/
theorem hasDerivAt_differentialEntropy_conv (hμ : MemLp id 2 μ) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (differentialEntropy (μ ∗ multivariateGaussian 0 (u • 1))).toReal)
      ((locationFisherInformation (smoothedDensity μ 1 √t)).toReal / 2) t := by
  by_cases hz : μ = 0
  · subst μ
    simp only [Measure.zero_conv, smoothedDensity_zero, locationFisherInformation_def,
      Pi.zero_apply, div_zero, ENNReal.ofReal_zero, lintegral_zero, ENNReal.toReal_zero, zero_div]
    exact hasDerivAt_const _ _
  have : NeZero μ := ⟨hz⟩
  have hJ := locationFisherInformation_smoothedDensity_eq_neg_integral_mul_laplacian hμ ht
  have hd := hasDerivAt_integral_smoothedDensity_mul_log hμ ht
  rw [← EReal.toReal_coe_ennreal, hJ, EReal.toReal_coe, neg_div]
  refine hd.neg.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [differentialEntropy_conv_multivariateGaussian hμ hu, EReal.toReal_coe,
    Pi.neg_apply]

/-- **The differential entropy increases along the heat flow.** In positive dimension, for a
nonzero finite measure with a finite second moment, `t ↦ h(μ ∗ N(0, t • 1))` is strictly
increasing on `(0, ∞)`: by de Bruijn's identity its derivative is half the Fisher information
of the smoothed density, which is positive. -/
theorem strictMonoOn_differentialEntropy_conv [Nonempty ι] [NeZero μ] (hμ : MemLp id 2 μ) :
    StrictMonoOn (fun t : ℝ ↦ differentialEntropy (μ ∗ multivariateGaussian 0 (t • 1)))
      (Set.Ioi 0) := by
  set f : ℝ → ℝ := fun u ↦ (differentialEntropy (μ ∗ multivariateGaussian 0 (u • 1))).toReal
  have hf : StrictMonoOn f (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun u hu ↦ (hasDerivAt_differentialEntropy_conv hμ hu).continuousAt.continuousWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ioi] at hu
    have hs : √u ≠ 0 := (sqrt_pos.mpr hu).ne'
    rw [(hasDerivAt_differentialEntropy_conv hμ hu).deriv]
    exact div_pos (ENNReal.toReal_pos (locationFisherInformation_smoothedDensity_pos hs).ne'
      (locationFisherInformation_smoothedDensity_ne_top hs)) two_pos
  intro a ha b hb hab
  have h := hf ha hb hab
  simp only [f, differentialEntropy_conv_multivariateGaussian hμ ha,
    differentialEntropy_conv_multivariateGaussian hμ hb, EReal.toReal_coe] at h
  simpa only [differentialEntropy_conv_multivariateGaussian hμ ha,
    differentialEntropy_conv_multivariateGaussian hμ hb] using EReal.coe_lt_coe_iff.2 h

end TauCeti
