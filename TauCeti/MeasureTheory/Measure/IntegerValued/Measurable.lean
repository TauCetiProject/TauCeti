/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Measurability of integer-valued measures finite on a fixed countable cover

On a countably generated measurable space, the integer-valued measures which are finite on each set
of a countable measurable cover form a measurable set of measures: integrality can be checked on
the traces of a countable generating π-system on the sets of the cover.

## Main results

* `MeasureTheory.Measure.measurableSet_setOf_isIntegerValued_and_ne_top`: the integer-valued
  measures which are finite on the sets of a countable measurable cover form a measurable set.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- On a countably generated measurable space, the integer-valued measures which are finite on each
set `s n` of a countable measurable cover form a measurable set of measures. -/
theorem measurableSet_setOf_isIntegerValued_and_ne_top {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n))
    (hcover : ⋃ n, s n = univ) :
    MeasurableSet {μ : Measure X | μ.IsIntegerValued ∧ ∀ n, μ (s n) ≠ ∞} := by
  obtain ⟨C, hC, hpi, huniv, hgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have hCm (B) (hB : B ∈ C) : MeasurableSet B := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have h : {μ : Measure X | μ.IsIntegerValued ∧ ∀ n, μ (s n) ≠ ∞} =
      ⋂ n, ⋂ B ∈ C, ⋃ k : ℕ, {μ : Measure X | μ (B ∩ s n) = (k : ℝ≥0∞)} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine ⟨fun hμ n B hB ↦ hμ.1.exists_eq_natCast ((hCm B hB).inter (hs n))
      ((measure_mono inter_subset_right).trans_lt (hμ.2 n).lt_top), fun hμ ↦ ⟨?_, fun n ↦ ?_⟩⟩
    · refine isIntegerValued_of_restrict hcover fun n ↦
        isIntegerValued_of_isPiSystem hgen hpi (fun B hB ↦ ?_) ?_
      · simpa only [restrict_apply (hCm B hB)] using hμ n B hB
      · simpa only [restrict_apply MeasurableSet.univ] using hμ n univ huniv
    · obtain ⟨k, hk⟩ := hμ n univ huniv
      rw [← univ_inter (s n), hk]
      exact ENNReal.natCast_ne_top k
  rw [h]
  exact .iInter fun n ↦ .biInter hC fun B hB ↦ .iUnion fun k ↦
    measurable_coe ((hCm B hB).inter (hs n)) (measurableSet_singleton _)

end MeasureTheory.Measure
