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

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {q : ℝ → X} {p : ℝ}

/-- A shift of the time origin preserves the law of a periodic trajectory. -/
theorem measurePreserving_flowEmpiricalMeasure_of_periodic [HasOuterApproxClosed X]
    (hq : Measurable q) (hp : 0 < p) (hper : Function.Periodic q p)
    {F : X → X} (hF : Measurable F) {s : ℝ} (he : ∀ t, F (q t) = q (s + t)) :
    MeasurePreserving F (flowEmpiricalMeasure q p) (flowEmpiricalMeasure q p) := by
  have := isProbabilityMeasure_flowEmpiricalMeasure hq hp
  refine ⟨hF, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hF.aemeasurable f.continuous.aestronglyMeasurable,
    integral_flowEmpiricalMeasure (f := fun x ↦ f (F x)) hq hp.le
      (f.continuous.measurable.comp hF),
    integral_flowEmpiricalMeasure hq hp.le f.continuous.measurable,
    interval_average_eq_div, interval_average_eq_div]
  have h : Function.Periodic (fun t ↦ f (q t)) p := fun t ↦ congrArg f (hper t)
  simp only [he]
  rw [intervalIntegral.integral_comp_add_left (fun t ↦ f (q t)) s, add_zero,
    h.intervalIntegral_add_eq s 0, zero_add]

end TauCeti
