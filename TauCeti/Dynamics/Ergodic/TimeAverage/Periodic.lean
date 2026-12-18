/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.TimeAverage.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The empirical measure of a periodic trajectory

A measurable map that acts by a time shift preserves the measure of one period.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]
  {q : ℝ → X} {p : ℝ}

/-- A shift of the time origin preserves the law of a periodic trajectory. -/
theorem measurePreserving_flowEmpiricalMeasure_of_periodic
    (hq : Measurable q) (hper : Function.Periodic q p)
    {F : X → X} (hF : Measurable F) {s : ℝ} (he : ∀ t, F (q t) = q (t + s)) :
    MeasurePreserving F (flowEmpiricalMeasure q p) (flowEmpiricalMeasure q p) := by
  refine ⟨hF, ?_⟩
  rcases le_or_gt p 0 with hp | hp
  · simp [hp]
  have := isProbabilityMeasure_flowEmpiricalMeasure hq hp
  refine Measure.ext fun A hA ↦ ?_
  let f := A.indicator (1 : X → ℝ)
  have h : Function.Periodic (fun t ↦ f (q t)) p := hper.comp f
  have hi (t : ℝ) : (F ⁻¹' A).indicator (1 : X → ℝ) (q t) = f (q (t + s)) := by
    by_cases ht : q (t + s) ∈ A
    · have ht' : q t ∈ F ⁻¹' A := by change F (q t) ∈ A; rwa [he]
      simp only [f, Set.indicator_of_mem ht', Set.indicator_of_mem ht, Pi.one_apply]
    · have ht' : q t ∉ F ⁻¹' A := by change F (q t) ∉ A; rwa [he]
      simp only [f, Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [Measure.real, Measure.map_apply hF hA]
  change (flowEmpiricalMeasure q p).real (F ⁻¹' A) = _
  rw [flowEmpiricalMeasure_apply_eq_intervalAverage_indicator hq hp.le (hF hA),
    flowEmpiricalMeasure_apply_eq_intervalAverage_indicator hq hp.le hA]
  simp_rw [hi, interval_average_eq_div]
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ f (q t)) s, zero_add, add_comm p s,
    h.intervalIntegral_add_eq s 0, zero_add]

end TauCeti
