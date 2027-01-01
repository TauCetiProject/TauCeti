/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximation of a countable union by finitely many compact pieces

Let `μ` be a measure that is inner regular for compact sets, and let `A i` be countably many
measurable sets whose union has finite measure. Up to arbitrarily small measure, the union is
exhausted by finitely many compact sets `C i ⊆ A i`, one in each of the sets
(`MeasureTheory.exists_finset_isCompact_measure_iUnion_sdiff_lt`). If the sets `A i` are disjoint,
then so are the compact pieces. This is the form in which a measure or a current given by countably
many charts is approximated by finitely many compact charts.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

/-- **Finitely many compact pieces exhaust a countable union.** If `μ` is inner regular for compact
sets and the union of the countably many measurable sets `A i` has finite measure, then for every
`ε > 0` there are compact sets `C i ⊆ A i` and a finite set `s` of indices such that the part of the
union outside `⋃ i ∈ s, C i` has measure less than `ε`. -/
theorem exists_finset_isCompact_measure_iUnion_sdiff_lt {X ι : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [Countable ι] {μ : Measure X}
    [μ.InnerRegularCompactLTTop] {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hμ : μ (⋃ i, A i) ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C : ι → Set X) (s : Finset ι), (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ A i) ∧
      μ ((⋃ i, A i) \ ⋃ i ∈ s, C i) < ε := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε ι
  choose C hCA hC hCδ using fun i ↦ (hA i).exists_isCompact_sdiff_lt
    (ne_top_of_le_ne_top hμ (measure_mono (subset_iUnion A i))) (hδ i).ne'
  have hlt : μ ((⋃ i, A i) \ ⋃ i, C i) < ε :=
    calc μ ((⋃ i, A i) \ ⋃ i, C i) ≤ μ (⋃ i, A i \ C i) := by
          refine measure_mono ?_
          rw [iUnion_sdiff]
          exact iUnion_mono fun i ↦ sdiff_subset_sdiff_right (subset_iUnion C i)
      _ ≤ ∑' i, δ i := (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ (hCδ i).le)
      _ < ε := hδε
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun s : Finset ι ↦ (⋃ i, A i) \ ⋃ i ∈ s, C i)
    (fun s ↦ ((MeasurableSet.iUnion hA).diff
      (s.measurableSet_biUnion fun i _ ↦ (hC i).measurableSet)).nullMeasurableSet)
    (fun _ _ h ↦ sdiff_subset_sdiff_right (biUnion_subset_biUnion_left h))
    ⟨∅, by simpa using hμ⟩
  rw [← sdiff_iUnion, ← iUnion_eq_iUnion_finset] at hlim
  obtain ⟨s, hs⟩ := (hlim.eventually_lt_const hlt).exists
  exact ⟨C, s, hC, hCA, hs⟩

end MeasureTheory
