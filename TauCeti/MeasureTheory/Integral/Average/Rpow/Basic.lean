/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Average

/-!
# Averages of real powers

Monotonicity, dominated convergence, and vanishing for averages of real powers `f ^ p` and
`(f + δ) ^ p`.

## Main results

* `TauCeti.integrable_and_average_rpow_le`: for `f ≥ 0`, `δ ≥ 0` and `s ≥ 0`, if `(f + δ) ^ s` is
  integrable then so is `f ^ s`, with an average that is at most as large.
* `TauCeti.tendsto_average_add_rpow`: dominated convergence for the averages of `(f + δ k) ^ p`,
  for `p ≥ 0`, `f` in `Lᵖ` and `δ k` tending to `0` along any filter.
* `TauCeti.ae_eq_zero_of_setAverage_rpow_eq_zero`: a nonnegative function whose `p`-th power is
  integrable over a set of finite measure, with vanishing average, vanishes almost everywhere there.
* `TauCeti.average_rpow_le_average_add_const_rpow`: for `p ≥ 0`, `δ ≥ 0` and `f ≥ 0`, the average of
  `f ^ p` is at most that of `(f + δ) ^ p`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

/-- If `f ≥ 0` and `(f + δ)^s` is integrable, with `δ ≥ 0` and `s ≥ 0`, then so is `f^s`, and its
average is at most that of `(f + δ)^s`. -/
theorem integrable_and_average_rpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {δ s : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hf0 : ∀ᵐ y ∂μ, 0 ≤ f y) (hint' : Integrable (fun y => (f y + δ) ^ s) μ) :
    Integrable (fun y => f y ^ s) μ ∧ ⨍ y, f y ^ s ∂μ ≤ ⨍ y, (f y + δ) ^ s ∂μ := by
  -- For `s = 0` both powers are identically `1`.
  rcases hs.eq_or_lt with rfl | hs
  · simpa using hint'
  -- Measurability of `f` is recovered from that of `(f + δ) ^ s` by inverting the power.
  have hf : AEMeasurable f μ :=
    ((hint'.aemeasurable.pow_const s⁻¹).sub_const δ).congr <| hf0.mono fun y hy => by
      simp only [Real.rpow_rpow_inv (add_nonneg hy hδ) hs.ne', add_sub_cancel_right]
  have hle : ∀ᵐ y ∂μ, f y ^ s ≤ (f y + δ) ^ s :=
    hf0.mono fun y hy => Real.rpow_le_rpow hy (by linarith) hs.le
  have hint : Integrable (fun y => f y ^ s) μ := by
    refine hint'.mono' (hf.pow_const s).aestronglyMeasurable ?_
    filter_upwards [hf0, hle] with y hy hyle
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hy _)]
  exact ⟨hint, average_mono_ae hint hint' hle⟩

/-- Dominated convergence for the averages of `(f + δ k)^p`, for `f` in `Lᵖ`, `p ≥ 0` and `δ k`
tending to `0` along any filter: `⨍ (f + δ k)^p → ⨍ f^p`. If the measure is infinite, the averages
are `0`. -/
theorem tendsto_average_add_rpow {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ} {l : Filter ι} {δ : ι → ℝ} (hp : 0 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hδ : Filter.Tendsto δ l (nhds 0)) :
    Filter.Tendsto (fun k => ⨍ y, (f y + δ k) ^ p ∂μ) l (nhds (⨍ y, f y ^ p ∂μ)) := by
  -- For `p = 0` both powers are identically `1`.
  rcases hp.eq_or_lt with rfl | hp
  · simpa using tendsto_const_nhds
  by_cases hμ : IsFiniteMeasure μ
  swap
  · simpa [average_eq, measureReal_def, not_isFiniteMeasure_iff.1 hμ] using tendsto_const_nhds
  -- For `|t| ≤ 1`, `|(f + t)^p| ≤ (|f| + 1)^p`, which is integrable since `f ∈ Lᵖ`.
  have hbound : Integrable (fun y => (|f y| + 1) ^ p) μ :=
    (hf.abs.add (memLp_const 1)).integrable_rpow hp
  -- Dominated convergence needs a countably generated filter, so apply it along `𝓝 0` in `ℝ`.
  have hlim : Filter.Tendsto (fun t : ℝ => ∫ y, (f y + t) ^ p ∂μ)
      (nhds 0) (nhds (∫ y, f y ^ p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun t => ?_) ?_ hbound ?_
    · exact ((hf.aestronglyMeasurable.aemeasurable.add_const _).pow_const p).aestronglyMeasurable
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
      refine Filter.Eventually.of_forall fun y => (Real.abs_rpow_le_abs_rpow _ _).trans ?_
      exact Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (by gcongr)) hp.le
    · exact Filter.Eventually.of_forall fun y =>
        (Real.continuousAt_rpow_const _ p (Or.inr hp.le)).tendsto.comp
          ((continuous_const_add (f y)).tendsto' 0 (f y) (add_zero _))
  simp only [average_eq, smul_eq_mul]
  exact (hlim.comp hδ).const_mul _

/-- If the `p`-th power of a nonnegative function is integrable over a set of finite measure, with
vanishing average, then the function vanishes almost everywhere on the set. The exponent `p` is any
real number. -/
theorem ae_eq_zero_of_setAverage_rpow_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {p : ℝ} {g : α → ℝ} (hs : μ s ≠ ⊤)
    (hint : IntegrableOn (fun x => g x ^ p) s μ) (hg0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ g x)
    (havg : ⨍ x in s, g x ^ p ∂μ = 0) : ∀ᵐ x ∂μ.restrict s, g x = 0 := by
  have h0 : ∫ x in s, g x ^ p ∂μ = 0 := by
    rw [← measure_smul_setAverage _ hs, havg, smul_zero]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (hg0.mono fun x hx => Real.rpow_nonneg hx _) hint).1 h0
  filter_upwards [hzero, hg0] with x h1 h2
  exact ((Real.rpow_eq_zero_iff_of_nonneg h2).1 h1).1

/-- For `f ≥ 0`, `p ≥ 0` and `δ ≥ 0`, the average of `f ^ p` is at most that of `(f + δ) ^ p`. If
`(f + δ) ^ p` is not integrable, both averages are `0`. -/
theorem average_rpow_le_average_add_const_rpow {α : Type*} [MeasurableSpace α]
    {m : Measure α} {f : α → ℝ} {p δ : ℝ} (hp : 0 ≤ p)
    (hδ : 0 ≤ δ) (hf0 : ∀ᵐ y ∂m, 0 ≤ f y) :
    ⨍ y, f y ^ p ∂m ≤ ⨍ y, (f y + δ) ^ p ∂m := by
  by_cases hint' : Integrable (fun y => (f y + δ) ^ p) m
  · exact (integrable_and_average_rpow_le hp hδ hf0 hint').2
  rw [average_undef hint']
  by_cases hm : IsFiniteMeasure m
  swap
  · simp [average_eq, measureReal_def, not_isFiniteMeasure_iff.1 hm]
  -- On a finite measure space, integrability of `f ^ p` would give that of `(f + δ) ^ p`.
  refine (average_undef fun hint => hint' ?_).le
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hf : AEMeasurable f m :=
    (hint.aemeasurable.pow_const p⁻¹).congr <| hf0.mono fun _ hy => Real.rpow_rpow_inv hy hp.ne'
  have hfp : MemLp f (ENNReal.ofReal p) m :=
    (memLp_ofReal_iff_integrable_norm_rpow hp hf.aestronglyMeasurable).2 <|
      hint.congr <| hf0.mono fun _ hy => by simp only [Real.norm_of_nonneg hy]
  exact (hfp.add (memLp_const δ)).integrable_rpow hp

end TauCeti
