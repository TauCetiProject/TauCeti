/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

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
  `y ↦ f (t / (n + 1) * y)` against the Gamma laws of shape `n + 1` and rate `1` tend to `f t`.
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
  have hmeas : AEStronglyMeasurable f μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact hf.continuousOn.aestronglyMeasurable measurableSet_Ioi
  have hX : MemLp id 2 μ := memLp_id_gammaMeasure ha hr
  have hY : MemLp (fun x ↦ x - a / r) 2 μ := hX.sub (memLp_const _)
  have hbound : ∀ᵐ x ∂μ, ‖f x - f (a / r)‖ ≤ (K : ℝ) * ‖x - a / r‖ := by
    filter_upwards [hμ] with x hx
    simpa only [dist_eq_norm] using hf.dist_le_mul x hx (a / r) (div_pos ha hr)
  have hdom := hY.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdom' := hdom.const_mul (K : ℝ)
  have hdiff : Integrable (fun x ↦ f x - f (a / r)) μ :=
    hdom'.mono' (hmeas.sub aestronglyMeasurable_const) hbound
  have hfInt : Integrable f μ := (hdiff.add (integrable_const (f (a / r)))).congr
    (.of_forall fun _ ↦ sub_add_cancel _ _)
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
  -- The Gamma law is the zero measure when one of its parameters is zero.
  rcases ha.eq_or_lt with rfl | ha
  · have h0 : gammaPDF 0 r = 0 := by ext; simp [gammaPDF, gammaPDFReal]
    simp [gammaMeasure, h0]
  rcases hr.eq_or_lt with rfl | hr
  · have h0 : gammaPDF a 0 = 0 := by ext; simp [gammaPDF, gammaPDFReal, ha.ne']
    simp [gammaMeasure, h0]
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hμ : ∀ᵐ x ∂gammaMeasure a r, x ∈ Ioi (0 : ℝ) := ae_pos_gammaMeasure a r
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) :=
    (memLp_id_gammaMeasure ha hr).integrable (by norm_num)
  have hint : ∀ u : ℝ, 0 ≤ u → Integrable (fun x ↦ f (u * x)) (gammaMeasure a r) := by
    intro u hu
    have hmeas : AEStronglyMeasurable (fun x ↦ f (u * x)) (gammaMeasure a r) := by
      rw [← Measure.restrict_eq_self_of_ae_mem hμ]
      exact (hf.continuousOn.comp (by fun_prop) fun x hx ↦
        mul_nonneg hu (mem_Ioi.mp hx).le).aestronglyMeasurable measurableSet_Ioi
    refine ((hid.const_mul (K * u)).add (integrable_const ‖f 0‖)).mono' hmeas ?_
    filter_upwards [hμ] with x hx
    have hux : 0 ≤ u * x := mul_nonneg hu (mem_Ioi.mp hx).le
    have h := hf.norm_sub_le hux self_mem_Ici
    rw [sub_zero, Real.norm_of_nonneg hux, ← mul_assoc] at h
    exact (norm_le_norm_sub_add _ (f 0)).trans (add_le_add_left h _)
  rw [← integral_sub (hint t ht) (hint s hs)]
  calc
    _ ≤ ∫ x, K * |t - s| * x ∂gammaMeasure a r := by
      refine norm_integral_le_of_norm_le (hid.const_mul _) ?_
      filter_upwards [hμ] with x (hx : 0 < x)
      have h := hf.norm_sub_le (mul_nonneg ht hx.le) (mul_nonneg hs hx.le)
      rwa [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hx.le, ← mul_assoc] at h
    _ = _ := by
      rw [integral_const_mul, integral_id_gammaMeasure ha hr]
      ring


/-- If `f` is Lipschitz on `[0, ∞)`, then for `t > 0` the averages of `y ↦ f (t / (n + 1) * y)`
against the Gamma laws of shape `n + 1` and rate `1` tend to `f t`. -/
theorem tendsto_integral_gammaMeasure_comp_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {K : ℝ≥0} (hf : LipschitzOnWith K f (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ ∫ y, f (t / (n + 1 : ℕ) * y) ∂gammaMeasure (n + 1 : ℕ) 1) atTop
      (𝓝 (f t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ K * t * (√(n + 1 : ℕ))⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1))).inv_tendsto_atTop.const_mul (K * t : ℝ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hu : 0 < t / (n + 1 : ℕ) := by positivity
  rw [← (measurableEmbedding_mulLeft₀ hu.ne').integral_map, gammaMeasure_map_const_mul hu,
    one_div_div]
  have h := norm_integral_gammaMeasure_sub_le hn (div_pos hn ht) (hf.mono Ioi_subset_Ici_self)
  rw [div_div_cancel₀ hn.ne'] at h
  refine h.trans_eq ?_
  rw [div_div_eq_mul_div, mul_right_comm, mul_div_assoc, Real.sqrt_div_self', one_div]

end TauCeti.Probability
