/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Lipschitz

/-!
# Lipschitz tests of a Gamma law

The average of a Lipschitz test differs from its value at the mean by at most the Lipschitz
constant times the standard deviation. For a Gamma law of shape `a` and rate `r`, this gives
the error bound `K * √a / r` used to approximate a function by normalized Laplace coefficients.

The averages of the dilations `x ↦ f (t * x)` of a Lipschitz function `f` are Lipschitz in `t`, with
the constant of `f` multiplied by the mean `a / r`.

## Main results

* `TauCeti.Probability.norm_integral_gammaMeasure_sub_le`: the distance from the average to the
  value at the mean.
* `TauCeti.Probability.norm_integral_gammaMeasure_comp_mul_sub_le`: the averages of the dilations
  depend on the dilation factor in a Lipschitz way.
* `TauCeti.Probability.tendsto_integral_gammaMeasure_comp_mul`: the averages of
  `y ↦ f (t / a * y)` against the Gamma laws of shape `a` and rate `1` tend to `f t` as `a → ∞`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- Averaging a function that is `K`-Lipschitz on the positive ray against a Gamma law changes
its value at the mean `a / r` by at most `K * √a / r`. -/
theorem norm_integral_gammaMeasure_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {f : ℝ → E} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Ioi 0)) :
    ‖(∫ x, f x ∂gammaMeasure a r) - f (a / r)‖ ≤ (K : ℝ) * √a / r := by
  set μ := gammaMeasure a r
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure ha hr
  have hμ : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := ae_pos_gammaMeasure a r
  have hX : MemLp id 2 μ := memLp_id_gammaMeasure ha hr
  have hY : MemLp (fun x ↦ x - a / r) 2 μ := hX.sub (memLp_const _)
  have hbound : ∀ᵐ x ∂μ, ‖f x - f (a / r)‖ ≤ (K : ℝ) * ‖x - a / r‖ := by
    filter_upwards [hμ] with x hx
    simpa only [dist_eq_norm] using hf.dist_le_mul x hx (a / r) (div_pos ha hr)
  have hdom := hY.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdom' := hdom.const_mul (K : ℝ)
  have hfInt := hf.integrable_of_ae_mem measurableSet_Ioi hμ (hX.integrable (by norm_num))
  have hmean : (∫ x, x ∂μ) = a / r := integral_id_gammaMeasure ha hr
  have hvar : (∫ x, ‖x - a / r‖ ^ 2 ∂μ) = a / r ^ 2 := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs, hmean] using
      (variance_eq_integral hX.aemeasurable).symm.trans (variance_id_gammaMeasure ha hr)
  have hdev : (∫ x, ‖x - a / r‖ ∂μ) ≤ √a / r := by
    have hCS := hY.norm.integrable_sq.abs_integral_le_sqrt_integral_sq (μ := μ) (by simp)
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hvar, Real.sqrt_div ha.le,
      Real.sqrt_sq hr.le] at hCS
    exact hCS
  calc
    _ = ‖∫ x, f x - f (a / r) ∂μ‖ := by
      rw [integral_sub hfInt (integrable_const _), integral_const]
      simp
    _ ≤ ∫ x, (K : ℝ) * ‖x - a / r‖ ∂μ := norm_integral_le_of_norm_le hdom' hbound
    _ ≤ _ := by rw [integral_const_mul, mul_div_assoc]; gcongr

/-- If `f` is `K`-Lipschitz on `[0, ∞)`, then the averages of its dilations `x ↦ f (t * x)`,
`0 ≤ t`, against the Gamma law of shape `a` and rate `r` are Lipschitz in `t` with constant
`K * (a / r)`. -/
theorem norm_integral_gammaMeasure_comp_mul_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) {f : ℝ → E} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Ici 0)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖(∫ x, f (t * x) ∂gammaMeasure a r) - ∫ x, f (s * x) ∂gammaMeasure a r‖ ≤
      K * (a / r) * |t - s| := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [← integral_id_gammaMeasure ha hr]
  exact hf.norm_integral_comp_mul_sub_le ((ae_pos_gammaMeasure a r).mono fun _ hx ↦ hx.le)
    ((memLp_id_gammaMeasure ha hr).integrable (by norm_num)) hs ht

/-- If `f` is Lipschitz on `(0, ∞)`, then for `t > 0` the averages of `y ↦ f (t / a * y)`
against the Gamma laws of shape `a` and rate `1` tend to `f t` as `a → ∞`. -/
theorem tendsto_integral_gammaMeasure_comp_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {K : ℝ≥0} (hf : LipschitzOnWith K f (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a : ℝ ↦ ∫ y, f (t / a * y) ∂gammaMeasure a 1) atTop (𝓝 (f t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun a : ℝ ↦ K * t * (√a)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul (K * t : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hu := div_pos ht ha
  rw [← (measurableEmbedding_mulLeft₀ hu.ne').integral_map, gammaMeasure_map_const_mul hu,
    one_div_div]
  have h := norm_integral_gammaMeasure_sub_le ha (div_pos ha ht) hf
  rw [div_div_cancel₀ ha.ne'] at h
  refine h.trans_eq ?_
  rw [div_div_eq_mul_div, mul_right_comm, mul_div_assoc, Real.sqrt_div_self', one_div]

end TauCeti.Probability
