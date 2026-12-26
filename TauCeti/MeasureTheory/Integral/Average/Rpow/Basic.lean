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
  for `p > 0`, `f` in `Lᵖ` and `δ k` tending to `0` along any filter.
* `TauCeti.ae_eq_zero_of_setAverage_rpow_eq_zero`: for `0 < p ≤ q`, a nonnegative `Lᵠ` function
  whose `p`-th power has vanishing average over a set of finite measure vanishes almost everywhere
  there.
* `TauCeti.average_rpow_le_average_add_const_rpow`: for `p > 0`, `δ ≥ 0` and `f ≥ 0` in `Lᵖ` on a
  finite measure space, the average of `f ^ p` is at most that of `(f + δ) ^ p`.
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
  have hf : AEStronglyMeasurable f μ :=
    (((hint'.aemeasurable.pow_const s⁻¹).sub_const δ).aestronglyMeasurable).congr <| by
      filter_upwards [hf0] with y hy
      rw [Real.rpow_rpow_inv (by linarith) hs.ne']
      ring
  have hle : ∀ᵐ y ∂μ, f y ^ s ≤ (f y + δ) ^ s :=
    hf0.mono fun y hy => Real.rpow_le_rpow hy (by linarith) hs.le
  have hint : Integrable (fun y => f y ^ s) μ := by
    refine hint'.mono' (hf.aemeasurable.pow_const s).aestronglyMeasurable ?_
    filter_upwards [hf0, hle] with y hy hyle
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hy _)]
  exact ⟨hint, average_mono_ae hint hint' hle⟩

/-- Dominated convergence for the averages of `(f + δ k)^p`, for `f` in `Lᵖ`, `0 < p` and `δ k`
tending to `0` along any filter: `⨍ (f + δ k)^p → ⨍ f^p`. If the measure is infinite, the averages
are `0`. -/
theorem tendsto_average_add_rpow {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ} {l : Filter ι} {δ : ι → ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hδ : Filter.Tendsto δ l (nhds 0)) :
    Filter.Tendsto (fun k => ⨍ y, (f y + δ k) ^ p ∂μ) l (nhds (⨍ y, f y ^ p ∂μ)) := by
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

/-- If a nonnegative function in `Lᵠ` of a set of finite measure has vanishing average of
its `p`-th power, for `0 < p ≤ q`, then it vanishes almost everywhere on the set. -/
theorem ae_eq_zero_of_setAverage_rpow_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {p : ℝ} {q : ℝ≥0∞} {g : α → ℝ} (hp : 0 < p)
    (hpq : ENNReal.ofReal p ≤ q) (hs : μ s ≠ ⊤)
    (hg : MemLp g q (μ.restrict s)) (hg0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ g x)
    (havg : ⨍ x in s, g x ^ p ∂μ = 0) : ∀ᵐ x ∂μ.restrict s, g x = 0 := by
  by_cases hs0 : μ s = 0
  · simp [Measure.restrict_eq_zero.2 hs0]
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : IntegrableOn (fun x => g x ^ p) s μ :=
    (hg.mono_exponent hpq).integrable_rpow hp
  rw [setAverage_eq, smul_eq_mul, mul_eq_zero, inv_eq_zero] at havg
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (hg0.mono fun x hx => Real.rpow_nonneg hx _) hint).1
    (havg.resolve_left (ENNReal.toReal_pos hs0 hs).ne')
  filter_upwards [hzero, hg0] with x h1 h2
  exact (Real.rpow_eq_zero h2 hp.ne').1 h1

/-- For `f ≥ 0` in `Lᵖ` on a finite measure space and `p > 0`, the average of `f ^ p` is at most
that of `(f + δ) ^ p` for `δ ≥ 0`. -/
theorem average_rpow_le_average_add_const_rpow {α : Type*} [MeasurableSpace α]
    {m : Measure α} [IsFiniteMeasure m] {f : α → ℝ} {p δ : ℝ} (hp : 0 < p)
    (hδ : 0 ≤ δ) (hf : MemLp f (ENNReal.ofReal p) m) (hf0 : ∀ᵐ y ∂m, 0 ≤ f y) :
    ⨍ y, f y ^ p ∂m ≤ ⨍ y, (f y + δ) ^ p ∂m := by
  exact (integrable_and_average_rpow_le hp.le hδ hf0
    ((hf.add (memLp_const δ)).integrable_rpow hp)).2

end TauCeti
