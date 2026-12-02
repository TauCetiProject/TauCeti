/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Bennett's inequality

Let `X₁, …, Xₙ` be independent square-integrable real random variables satisfying `Xᵢ ≤ b` almost
surely for some `b : ℝ`, and let `∑ᵢ E Xᵢ² ≤ v`. When `b ≠ 0`, Bennett's inequality bounds the
moment-generating function of the centred sum `S = ∑ᵢ (Xᵢ - E Xᵢ)` at `t ≥ 0` by
`exp (v / b² * (exp (b * t) - b * t - 1))`. Its upper tail bound holds for every `b : ℝ` and `ε ≥ 0`
as `exp (-(v / b² * bennettH (b * ε / v)))`, where `Real.bennettH` is defined in
`TauCeti.Analysis.SpecialFunctions.Log.Bennett`. At `ε = 0` (for `b ≠ 0` and `v > 0`),
`bennettH 0 = 0` yields `1` without division by zero; when `b = 0` (for `v, ε > 0`) or `v = 0`
(for `b, ε > 0`), division by zero makes the bound degenerate to `≤ 1` rather than the
sub-Gaussian limit (`b → 0`) or `0` (`v → 0⁺`). When `b < 0` and `1 + b * ε / v ≤ 0` with
`v, ε > 0`, the tail event is null; `Real.bennettH` is evaluated outside `[-1, ∞)` under
Mathlib's `Real.log` convention only when `1 + b * ε / v < 0` (where the right-hand side can
exceed `1`).

## Main results

* `Real.bennettH_eq_klFun`: Bennett's function is the Kullback–Leibler integrand
  `InformationTheory.klFun` at `1 + u`;
* `MeasureTheory.MemLp.mgf_sub_integral_le_bennett`: single-variable Bennett MGF bound;
* `ProbabilityTheory.iIndepFun.mgf_sum_sub_le_bennett`: Bennett's MGF bound;
* `ProbabilityTheory.iIndepFun.measureReal_sum_sub_ge_le_bennett`: Bennett's tail inequality.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*,
  J. Amer. Statist. Assoc. 57 (1962), 33–45.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

/-- Bennett's function is the Kullback–Leibler integrand `x * log x + 1 - x` at `x = 1 + u`. -/
theorem Real.bennettH_eq_klFun (u : ℝ) : u.bennettH = InformationTheory.klFun (1 + u) := by
  rw [Real.bennettH_def, InformationTheory.klFun_apply]
  ring

namespace MeasureTheory.MemLp

/-- **Bennett's single-variable moment-generating-function bound.** For a square-integrable
real variable `Y` bounded above by `b ≠ 0` almost surely on a measure space with `μ Set.univ ≤ 1`,
and for any `t ≥ 0`, `mgf (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) μ t ≤ exp ((E Y²) / b ^ 2 *
(exp (b * t) - b * t - 1))`. -/
theorem mgf_sub_integral_le_bennett {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {Y : Ω → ℝ} {b t : ℝ} (hY : MemLp Y 2 μ) (hμ : μ Set.univ ≤ 1) (hb : b ≠ 0) (ht : 0 ≤ t)
    (hle : ∀ᵐ ω ∂μ, Y ω ≤ b) :
    mgf (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) μ t ≤
      Real.exp ((∫ ω, Y ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1)) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  rcases ht.eq_or_lt with rfl | htpos
  · simpa [mgf_zero_fun, Measure.real] using ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
  have hYi : Integrable Y μ := hY.integrable one_le_two
  have hYi2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hexp : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ :=
    integrable_exp_mul_of_le t b ht hYi.aemeasurable hle
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * Y ω) - t * Y ω - 1 ≤
      (Y ω ^ 2 / b ^ 2) * (Real.exp (b * t) - b * t - 1) := by
    filter_upwards [hle] with ω hω
    have h := Real.exp_sub_sub_one_le_div_sq_mul (mul_le_mul_of_nonneg_left hω ht)
      (mul_ne_zero htpos.ne' hb)
    have hdiv : (t * Y ω / (t * b)) ^ 2 = Y ω ^ 2 / b ^ 2 := by
      rw [mul_div_mul_left _ _ htpos.ne', div_pow]
    rwa [hdiv, mul_comm t b] at h
  have hint1 : Integrable (fun ω ↦ Real.exp (t * Y ω) - t * Y ω - 1) μ :=
    (hexp.sub (hYi.const_mul t)).sub (integrable_const 1)
  have hint2 : Integrable (fun ω ↦ (Y ω ^ 2 / b ^ 2) * (Real.exp (b * t) - b * t - 1)) μ :=
    (hYi2.div_const _).mul_const _
  have hint_le : ∫ ω, (Real.exp (t * Y ω) - t * Y ω - 1) ∂μ ≤
      (∫ ω, Y ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1) := by
    have h0 := integral_mono_ae hint1 hint2 hpt
    have hR : ∫ ω, (Y ω ^ 2 / b ^ 2) * (Real.exp (b * t) - b * t - 1) ∂μ =
        (∫ ω, Y ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1) := by
      rw [integral_mul_const, integral_div]
    linarith
  exact (TauCeti.mgf_sub_integral_le_exp_integral_exp_mul_sub_sub_one hμ hYi).trans
    (Real.exp_le_exp.2 hint_le)

end MeasureTheory.MemLp

namespace ProbabilityTheory.iIndepFun

section Bennett

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Bennett's inequality at the level of the moment-generating function. -/
theorem mgf_sum_sub_le_bennett {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b v : ℝ} (hb : b ≠ 0)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) μ t ≤
      Real.exp (v / b ^ 2 * (Real.exp (b * t) - b * t - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hφ : 0 ≤ Real.exp (b * t) - b * t - 1 := by linarith [Real.add_one_le_exp (b * t)]
  have hmeas : ∀ i ∈ s, AEMeasurable (X i) μ :=
    fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  have hcoord (i : ι) (hi : i ∈ s) :
      mgf (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ t ≤
        Real.exp ((∫ ω, X i ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1)) :=
    (hX i hi).mgf_sub_integral_le_bennett prob_le_one hb ht (hle i hi)
  refine (h_indep.mgf_sum_sub_const_le_exp_sum hmeas hcoord).trans (Real.exp_le_exp.2 ?_)
  rw [← Finset.sum_mul, ← Finset.sum_div]
  gcongr

private theorem ae_sum_sub_lt_of_nonpos {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    {s : Finset ι} {b v : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v)
    {ε : ℝ} (hε : 0 < ε) (h1u : 1 + b * ε / v ≤ 0) :
    ∀ᵐ ω ∂μ, ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ) < ε := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ae_of_all _ fun _ ↦ by simpa using hε
  have hv0 : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hvpos : 0 < v := (hv0.trans hv).lt_of_ne' fun hv0' ↦ by
    rw [hv0', div_zero, add_zero] at h1u; linarith
  have hbneg : b < 0 := by
    by_contra hbn
    have : 0 ≤ b * ε / v := div_nonneg (mul_nonneg (not_lt.1 hbn) hε.le) hvpos.le
    linarith
  have hterm (i : ι) (hi : i ∈ s) :
      ∀ᵐ ω ∂μ, X i ω - ∫ ω', X i ω' ∂μ < (∫ ω, X i ω ^ 2 ∂μ) / (-b) := by
    have hXi2 : Integrable (fun ω ↦ X i ω ^ 2) μ := (hX i hi).integrable_sq
    have : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure
        (sq_pos_of_neg hbneg).ne').1 <| hXi2.mono' aestronglyMeasurable_const
      ((hle i hi).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith)
    have hXi : Integrable (X i) μ := (hX i hi).integrable one_le_two
    have hle_sq : ∀ᵐ ω ∂μ, (-b) * (-X i ω) ≤ X i ω ^ 2 := by
      filter_upwards [hle i hi] with ω hω; nlinarith
    have hint_le : (-b) * (-∫ ω, X i ω ∂μ) ≤ ∫ ω, X i ω ^ 2 ∂μ := by
      simpa [integral_const_mul, integral_neg] using
        integral_mono_ae ((hXi.neg).const_mul (-b)) hXi2 hle_sq
    have hm_le : -∫ ω, X i ω ∂μ ≤ (∫ ω, X i ω ^ 2 ∂μ) / (-b) :=
      (le_div_iff₀' (neg_pos.2 hbneg)).2 hint_le
    filter_upwards [hle i hi] with ω hω; linarith
  filter_upwards [(Filter.eventually_all_finset s).2 hterm] with ω hω
  have hsum_lt : ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ) < ∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ) / (-b) :=
    Finset.sum_lt_sum_of_nonempty hsne hω
  have hv_le : ∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ) / (-b) ≤ v / (-b) := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hv (neg_pos.2 hbneg).le
  have hve : v / (-b) ≤ ε := by
    rw [div_le_iff₀ (neg_pos.2 hbneg)]
    have := mul_le_mul_of_nonneg_left h1u hvpos.le
    nlinarith [div_mul_cancel₀ (b * ε) hvpos.ne']
  linarith

/-- Bennett's upper tail inequality. At `ε = 0` (for `b ≠ 0` and `v > 0`), `bennettH 0 = 0`
yields `1` without division by zero; when `b = 0` or `v = 0`, division by zero makes the
right-hand side degenerate to `1`. When `b < 0` and `1 + b * ε / v ≤ 0` with `v, ε > 0`, the tail
event is null; `Real.bennettH` is evaluated outside `[-1, ∞)` under Mathlib's `Real.log`
convention only when `1 + b * ε / v < 0` (where the right-hand side can exceed `1`). -/
theorem measureReal_sum_sub_ge_le_bennett {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b v : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)} ≤
      Real.exp (-(v / b ^ 2 * (b * ε / v).bennettH)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases hε.eq_or_lt with rfl | hεpos
  · simp [measureReal_le_one]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [measureReal_le_one]
  have hv0 : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases (hv0.trans hv).eq_or_lt with rfl | hvpos
  · simp [measureReal_le_one]
  by_cases h1u : 0 < 1 + b * ε / v
  · have ht : 0 ≤ Real.log (1 + b * ε / v) / b := by
      simpa [div_eq_inv_mul, mul_comm] using Real.mul_log_sub_log_nonneg zero_lt_one h1u (c := b⁻¹)
        (by rw [add_sub_cancel_left, mul_div_assoc, inv_mul_cancel_left₀ hb]; positivity)
    set t : ℝ := Real.log (1 + b * ε / v) / b
    have hS_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ) ≤
        ∑ i ∈ s, (b - ∫ ω', X i ω' ∂μ) := by
      filter_upwards [(Filter.eventually_all_finset s).2 hle] with ω hω
      exact Finset.sum_le_sum fun i hi ↦ sub_le_sub_right (hω i hi) _
    have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) μ :=
      Finset.aemeasurable_fun_sum s fun i hi ↦
        (hX i hi).aestronglyMeasurable.aemeasurable.sub_const _
    calc μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)}
        ≤ Real.exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) μ t :=
          measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)
      _ ≤ Real.exp (-t * ε) * Real.exp (v / b ^ 2 * (Real.exp (b * t) - b * t - 1)) :=
          mul_le_mul_of_nonneg_left (h_indep.mgf_sum_sub_le_bennett hb hX hle hv ht) (exp_pos _).le
      _ = Real.exp (-(v / b ^ 2 * (b * ε / v).bennettH)) := by
          have hbt : b * t = Real.log (1 + b * ε / v) := mul_div_cancel₀ _ hb
          rw [← Real.exp_add, hbt, Real.exp_log h1u, Real.bennettH_def]
          congr 1
          simp only [t]
          field_simp
          ring
  · have hS_lt := ae_sum_sub_lt_of_nonpos hX hle hv hεpos (not_lt.1 h1u)
    have hnull : μ {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)} = 0 :=
      measure_mono_null (fun _ (hω : _ ≤ _) ↦ not_lt.2 hω) (ae_iff.1 hS_lt)
    rw [Measure.real, hnull, ENNReal.toReal_zero]
    positivity

end Bennett

end ProbabilityTheory.iIndepFun
