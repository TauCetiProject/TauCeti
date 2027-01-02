/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.LargeDeviations.Weak
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Measure.Tight.Coercive

/-!
# Exponential tightness of laws of random probability measures

Let `V` be a function on a Hausdorff space whose sublevel sets `{V ≤ r}`, for finite `r`, lie in
compact sets. The probability measures against which the integral of `V` is at most `r` form a
relatively compact set for the topology of weak convergence. So laws on the space of probability
measures are exponentially tight if the mass of the set where the integral of `V` exceeds `r` decays
at arbitrarily large exponential rates as `r` increases. One fixed rate is not enough.

## Main results

* `TauCeti.Probability.isExponentiallyTight_of_lintegral`: exponential tightness of measures on a
  space of probability measures, from the integrals of one function with relatively compact sublevel
  sets.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021), Lemma 24.17.
* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/LargeDeviationsRandomMeasure.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- **Exponential tightness on a space of probability measures.** On a Hausdorff space, let every
sublevel set `{V ≤ r}` with finite `r` lie in a compact set. If for every `L` there is an `r` such
that the masses `μ i {ν | r < ∫⁻ x, V x ∂ν}` have rate at least `L`, then the measures `μ i` are
exponentially tight. The function `V` need not be measurable. -/
theorem isExponentiallyTight_of_lintegral {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure (ProbabilityMeasure X)} {V : X → ℝ≥0∞}
    (hK : ∀ r : ℝ≥0, ∃ K, IsCompact K ∧ {x | V x ≤ r} ⊆ K)
    (h : ∀ L : ℝ, ∃ r : ℝ≥0, limsup (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (μ i {ν | r < ∫⁻ x, V x ∂(ν : Measure X)})) l ≤ -(L : EReal)) :
    IsExponentiallyTight l ε μ := by
  refine isExponentiallyTight_iff.2 fun L ↦ ?_
  obtain ⟨r, hr⟩ := h L
  refine ⟨closure {ν | ∫⁻ x, V x ∂(ν : Measure X) ≤ r}, isCompact_closure_of_isTightMeasureSet ?_,
    (ENNReal.limsup_coe_mul_log_mono (.of_forall fun i ↦ measure_mono fun ν hν ↦ ?_)).trans hr⟩
  · refine isTightMeasureSet_of_lintegral_le (V := V) (fun r ↦ ?_) (ENNReal.coe_ne_top (r := r)) ?_
    · obtain ⟨K, hKc, hVK⟩ := hK r
      exact ⟨K, hKc, hKc.isClosed.measurableSet, hVK⟩
    · rintro _ ⟨ν, hν, rfl⟩
      exact hν
  · exact mem_ofPred.2 (not_le.1 fun h ↦ hν (subset_closure h))

end TauCeti.Probability
