/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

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

@[simp] theorem timeAverageMeasure_of_nonpos (q : ℝ → X) (hT : T ≤ 0) :
    timeAverageMeasure q T = 0 := by
  simp [timeAverageMeasure_def, Ioc_eq_empty hT.not_gt, ProbabilityTheory.cond]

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

/-- The probability obtained by averaging along a trajectory for time `T`.
For nonpositive times we use the initial point. -/
noncomputable def timeAverageProbability (hq : Measurable q) (T : ℝ) :
    ProbabilityMeasure X :=
  if h : 0 < T then
    ⟨timeAverageMeasure q T, isProbabilityMeasure_timeAverageMeasure hq h⟩
  else ⟨Measure.dirac (q 0), inferInstance⟩

theorem toMeasure_timeAverageProbability (hq : Measurable q) (hT : 0 < T) :
    (timeAverageProbability hq T : Measure X) = timeAverageMeasure q T := by
  simp [timeAverageProbability, hT]

@[simp] theorem toMeasure_timeAverageProbability_of_nonpos (hq : Measurable q) (hT : T ≤ 0) :
    (timeAverageProbability hq T : Measure X) = Measure.dirac (q 0) := by
  simp [timeAverageProbability, not_lt.mpr hT]

/-- If a measurable set contains the trajectory on `[0,A]` with `A ≥ 0`, then its
complement has zero mass for all empirical probabilities at times `T ≤ A`. -/
theorem timeAverageProbability_compl_eq_zero (hq : Measurable q) {K : Set X}
    (hm : MeasurableSet K) {T A : ℝ} (hA : 0 ≤ A) (hT : T ≤ A)
    (hs : ∀ t ∈ Icc 0 A, q t ∈ K) :
    (timeAverageProbability hq T : Measure X) Kᶜ = 0 := by
  by_cases ht : 0 < T
  · have he : Ioc 0 T ∩ q ⁻¹' Kᶜ = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨ht', h⟩
      exact h (hs t ⟨ht'.1.le, ht'.2.trans hT⟩)
    rw [toMeasure_timeAverageProbability hq ht, timeAverageMeasure_def,
      Measure.map_apply hq hm.compl, ProbabilityTheory.cond_apply measurableSet_Ioc,
      he, measure_empty, mul_zero]
  rw [toMeasure_timeAverageProbability_of_nonpos hq (le_of_not_gt ht),
    Measure.dirac_apply' _ hm.compl, indicator_of_notMem (notMem_compl_iff.mpr
    (hs 0 ⟨le_rfl, hA⟩))]

end TauCeti
