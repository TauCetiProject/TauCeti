/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Product measures determined by rectangles over sets of positive finite measure

Two σ-finite measures `μ` and `ν` determine their product by its values on measurable rectangles.
It suffices to know the values on the rectangles `s ×ˢ t` whose first side has positive finite
measure and whose second side has finite measure, provided `μ ≠ 0`.
The values over null sets `s` follow by comparing `u ∪ s` with `u \ s`
for a set `u` of positive finite measure. This is the form needed when the mass of a rectangle is
only known after normalisation by `μ s`.

## Main results

* `MeasureTheory.Measure.prod_eq_of_forall_pos_of_lt_top`: a measure with the values `μ s * ν t`
  on the measurable rectangles with `0 < μ s < ∞` and `ν t < ∞` is `μ.prod ν`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Let `μ ≠ 0` and `ν` be σ-finite. If a measure `π` on `α × β` satisfies `π (s ×ˢ t) = μ s * ν t`
for all measurable `s`, `t` with `0 < μ s < ∞` and `ν t < ∞`, then `μ.prod ν = π`. -/
theorem prod_eq_of_forall_pos_of_lt_top {μ : Measure α} [SigmaFinite μ] {ν : Measure β}
    [SigmaFinite ν] {π : Measure (α × β)} (hμ : μ ≠ 0)
    (h : ∀ s, MeasurableSet s → 0 < μ s → μ s < ∞ →
      ∀ t, MeasurableSet t → ν t < ∞ → π (s ×ˢ t) = μ s * ν t) : μ.prod ν = π := by
  obtain ⟨u, hu, -, hu0, huf⟩ := μ.exists_subset_measure_lt_top (r := 0) .univ
    (pos_iff_ne_zero.2 (measure_univ_ne_zero.2 hμ))
  refine prod_eq_generateFrom (generateFrom_measurableSet_measure_lt_top μ)
    (generateFrom_measurableSet_measure_lt_top ν)
    (isPiSystem_measurableSet_measure_lt_top μ) (isPiSystem_measurableSet_measure_lt_top ν)
    (μ.toFiniteSpanningSetsIn.mono' fun _ hs ↦ hs)
    (ν.toFiniteSpanningSetsIn.mono' fun _ hs ↦ hs) fun s ⟨hs, hsf⟩ t ⟨ht, htf⟩ ↦ ?_
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · -- `u ∪ s` is the disjoint union of `s` and `u \ s`, and both `u ∪ s` and `u \ s` have the mass
    -- of `u`, so `s ×ˢ t` has mass zero.
    have hdiff : μ (u \ s) = μ u := measure_sdiff_null hs0
    have hunion : μ (u ∪ s) = μ u :=
      measure_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hs0))
    have hsplit := measure_union (μ := π) (disjoint_sdiff_right.set_prod_left t t)
      ((hu.diff hs).prod ht)
    rw [← union_prod, union_sdiff_self, union_comm s,
      h _ (hu.union hs) (hunion ▸ hu0) (hunion ▸ huf) t ht htf,
      h _ (hu.diff hs) (hdiff ▸ hu0) (hdiff ▸ huf) t ht htf, hunion, hdiff] at hsplit
    simpa [hs0] using ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top huf.ne htf.ne) hsplit.symm
  · exact h s hs (pos_iff_ne_zero.2 hs0) hsf t ht htf

end MeasureTheory.Measure
