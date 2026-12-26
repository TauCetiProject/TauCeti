/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Independence under a change of density

Let `m` and `m'` be independent σ-algebras under a measure `P`, and let `f` be a density which is
measurable for `m'`. If `f` is a probability density with respect to `P`, then `m` and `m'` are
still independent under the measure with density `f`, and the events of `m` keep their
probabilities: a change of measure which only uses the information in `m'` is not seen by `m`.

## Main results

* `ProbabilityTheory.Indep.withDensity_inter`: an event of `m` splits off from the reweighted
  measure as a factor `P A`, whatever the total mass of the density.
* `ProbabilityTheory.Indep.withDensity_apply`: an event of `m` keeps its probability.
* `ProbabilityTheory.Indep.withDensity`: `m` and `m'` are independent under the new measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Indep

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : Ω → ℝ≥0∞} {A B : Set Ω}

/-- If `m` and `m'` are independent under `P` and the density `f` is `m'`-measurable, then an event
`A` of `m` splits off from the measure with density `f` as the factor `P A`. -/
theorem withDensity_inter (h : Indep m m' P) (hm : m ≤ mΩ) (hm' : m' ≤ mΩ)
    (hf : Measurable[m'] f) (hA : MeasurableSet[m] A) (hB : MeasurableSet[m'] B) :
    P.withDensity f (A ∩ B) = P A * P.withDensity f B := by
  have hfB : Measurable[m'] (B.indicator f) := hf.indicator hB
  have h1 := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hm hm' h
    (measurable_const.indicator hA : Measurable[m] (A.indicator fun _ ↦ (1 : ℝ≥0∞))) hfB
  rw [withDensity_apply _ ((hm _ hA).inter (hm' _ hB)), withDensity_apply _ (hm' _ hB),
    ← lintegral_indicator ((hm _ hA).inter (hm' _ hB)), ← lintegral_indicator (hm' _ hB)]
  rw [lintegral_indicator_const (hm _ hA), one_mul] at h1
  simpa only [← inter_indicator_mul, one_mul] using h1

/-- If `m` and `m'` are independent under `P` and `f` is an `m'`-measurable probability density,
then every event of `m` has the same probability under `P` and under the measure with density
`f`. -/
theorem withDensity_apply (h : Indep m m' P) (hm : m ≤ mΩ) (hm' : m' ≤ mΩ)
    (hf : Measurable[m'] f) [IsProbabilityMeasure (P.withDensity f)] (hA : MeasurableSet[m] A) :
    P.withDensity f A = P A := by
  simpa using h.withDensity_inter hm hm' hf hA MeasurableSet.univ

/-- If `m` and `m'` are independent under `P`, they are independent under the measure with density
`f`, for every `m'`-measurable density `f` of total mass `1` or `0`. -/
theorem withDensity (h : Indep m m' P) (hm : m ≤ mΩ) (hm' : m' ≤ mΩ)
    (hf : Measurable[m'] f) [IsZeroOrProbabilityMeasure (P.withDensity f)] :
    Indep m m' (P.withDensity f) := by
  rw [Indep_iff]
  rcases eq_zero_or_isProbabilityMeasure (P.withDensity f) with h0 | _
  · simp [h0]
  intro A B hA hB
  rw [h.withDensity_inter hm hm' hf hA hB, h.withDensity_apply hm hm' hf hA]

end ProbabilityTheory.Indep
