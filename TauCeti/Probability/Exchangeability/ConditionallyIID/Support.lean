/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Exchangeability.ConditionallyIID.Moments

/-!
# A conditionally i.i.d. sample lies in the support of its directing measure

An independent sample from a probability measure on a second-countable space almost surely consists
of points of the support. The same is true conditionally: if a process is conditionally i.i.d. with
directing measure `ν`, almost surely all its terms lie in the support of `ν ω`.

The support depends on `ω`, so the statement cannot be read off from the law of one coordinate. It
follows from the joint law of the coordinate and the directing measure, tested on the pairs
`(p, x)` with `p B = 0` and `x ∈ B`, for the countably many sets `B` of a basis.

## Main results

* `TauCeti.Probability.ConditionallyIIDWith.ae_forall_mem_support`
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace Probability

variable {ι Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {X : ι → Ω → α}
  {ν : Ω → ProbabilityMeasure α}

/-- A term of a conditionally i.i.d. process almost surely avoids a given set whenever the
directing measure gives this set mass zero. -/
theorem ConditionallyIIDWith.ae_notMem_of_measure_eq_zero (h : ConditionallyIIDWith μ X ν) (i : ι)
    {B : Set α} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂μ, (ν ω : Measure α) B = 0 → X i ω ∉ B := by
  let s : Set (ProbabilityMeasure α) := {p | (p : Measure α) B = 0}
  have hs : MeasurableSet s :=
    MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hB (measurableSet_singleton 0)
  have key := h.lintegral_mul_indicator_single i (measurable_one.indicator hs) hB
  have hzero (ω : Ω) : s.indicator (1 : ProbabilityMeasure α → ℝ≥0∞) (ν ω) *
      (ν ω : Measure α) B = 0 := by
    by_cases hω : (ν ω : Measure α) B = 0 <;> simp [s, hω]
  have hm : AEMeasurable (fun ω ↦ s.indicator (1 : ProbabilityMeasure α → ℝ≥0∞) (ν ω) *
      (X i ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) ω) μ :=
    ((measurable_one.indicator hs).comp h.measurable_directing).aemeasurable.mul
      (aemeasurable_one.indicator₀ ((h.aemeasurable i).nullMeasurableSet_preimage hB))
  simp only [hzero, lintegral_zero] at key
  rw [lintegral_eq_zero_iff' hm] at key
  filter_upwards [key] with ω hω h0 hX
  simp [s, h0, hX] at hω

/-- **A conditionally i.i.d. sample lies in the support of its directing measure.** Almost surely,
every term of a conditionally i.i.d. process belongs to the support of the directing measure. -/
theorem ConditionallyIIDWith.ae_forall_mem_support [Countable ι] [TopologicalSpace α]
    [SecondCountableTopology α] [OpensMeasurableSpace α] (h : ConditionallyIIDWith μ X ν) :
    ∀ᵐ ω ∂μ, ∀ i, X i ω ∈ (ν ω : Measure α).support := by
  refine ae_all_iff.2 fun i ↦ ?_
  have hB : ∀ᵐ ω ∂μ, ∀ B ∈ countableBasis α, (ν ω : Measure α) B = 0 → X i ω ∉ B :=
    (ae_ball_iff (countable_countableBasis α)).2 fun B hB ↦
      h.ae_notMem_of_measure_eq_zero i (isOpen_of_mem_countableBasis hB).measurableSet
  filter_upwards [hB] with ω hω
  refine ((isBasis_countableBasis α).nhds_hasBasis.mem_measureSupport).2 fun B hBi ↦ ?_
  exact pos_iff_ne_zero.2 fun h0 ↦ hω B hBi.1 h0 hBi.2

end Probability

end TauCeti
