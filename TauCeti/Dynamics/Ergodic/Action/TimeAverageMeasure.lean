/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.Probability.ConditionalProbability

/-!
# Empirical measures of trajectories

`TauCeti.timeAverageMeasure q T` is the image of normalized length on `(0, T]`
under the trajectory `q`. Integration against this measure gives the interval
average of an observable along the trajectory.
-/

public section

open MeasureTheory Set
open scoped ProbabilityTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {q : ℝ → X} {T : ℝ}

/-- The empirical measure of a trajectory up to time `T`. It is zero for `T ≤ 0`. -/
noncomputable def timeAverageMeasure (q : ℝ → X) (T : ℝ) : Measure X :=
  (volume[|Ioc 0 T]).map q

theorem timeAverageMeasure_def (q : ℝ → X) (T : ℝ) :
    timeAverageMeasure q T = (volume[|Ioc 0 T]).map q := by rfl

/-- A measurable trajectory gives a probability measure at each positive time. -/
theorem isProbabilityMeasure_timeAverageMeasure (hq : Measurable q) (hT : 0 < T) :
    IsProbabilityMeasure (timeAverageMeasure q T) := by
  apply (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · simpa [Real.volume_Ioc] using hT
  · simp [Real.volume_Ioc]

/-- An integral against the empirical measure equals the time average. -/
theorem integral_timeAverageMeasure (hq : Measurable q) (hT : 0 ≤ T)
    {f : X → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂timeAverageMeasure q T) = ⨍ t in (0 : ℝ)..T, f (q t) := by
  rw [timeAverageMeasure, integral_map hq.aemeasurable hf.aestronglyMeasurable,
    uIoc_of_le hT, setAverage_eq', ProbabilityTheory.cond]

/-- Every empirical measure gives zero mass to the complement of a measurable
set containing the trajectory. -/
theorem timeAverageMeasure_compl_eq_zero (hq : Measurable q) {s : Set X}
    (hs : MeasurableSet s) (hsq : range q ⊆ s) (T : ℝ) :
    timeAverageMeasure q T sᶜ = 0 := by
  have he : q ⁻¹' sᶜ = ∅ := eq_empty_of_forall_notMem fun t ht ↦ ht (hsq (mem_range_self t))
  rw [timeAverageMeasure, Measure.map_apply hq hs.compl, he, measure_empty]

end TauCeti
