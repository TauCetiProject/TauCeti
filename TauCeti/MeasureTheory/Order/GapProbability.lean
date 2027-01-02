/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Gap probabilities and the supremum of a random family

If no value of a family is larger than `s`, then none lies in `(s, b]`; and if none lies in
`(s, b]`, then either none is larger than `s`, or their supremum is larger than `b`. For a random
family which is almost surely bounded above, this compares the probability of the gap `(s, b]` with
the distribution function of the supremum.

## Main results

* `TauCeti.measureReal_forall_notMem_Ioc_mem_Icc`: the comparison, for a finite measure.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- **Comparison of a gap probability with the law of the supremum.** For a nonempty random family
`X` which is almost surely bounded above, the probability that no `X ω i` lies in `(s, b]` is at
least the probability that the supremum of the family is at most `s`, and exceeds it by at most the
probability that the supremum is larger than `b`. -/
theorem measureReal_forall_notMem_Ioc_mem_Icc {Ω ι α : Type*} [MeasurableSpace Ω] [Nonempty ι]
    [ConditionallyCompleteLinearOrder α] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → α}
    (hX : ∀ᵐ ω ∂P, BddAbove (range (X ω))) (s b : α) :
    P.real {ω | ∀ i, X ω i ∉ Ioc s b} ∈ Icc (P.real {ω | ⨆ i, X ω i ≤ s})
      (P.real {ω | ⨆ i, X ω i ≤ s} + P.real {ω | b < ⨆ i, X ω i}) := by
  refine ⟨ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hX.mono fun ω h hω i ↦
      notMem_Ioc_of_le ((le_ciSup h i).trans hω))),
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hX.mono fun ω h hω ↦ ?_))).trans
      (measureReal_union_le _ _)⟩
  refine (le_or_gt (⨆ i, X ω i) s).imp id fun hs ↦ ?_
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hs
  exact (not_le.1 fun hb ↦ hω i ⟨hi, hb⟩).trans_le (le_ciSup h i)

end TauCeti
