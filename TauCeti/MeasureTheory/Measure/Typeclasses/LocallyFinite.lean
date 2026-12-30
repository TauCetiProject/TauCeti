/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# σ-finiteness from finite neighbourhoods of almost every point

A locally finite measure on a second countable space is σ-finite
(`MeasureTheory.Measure.sigmaFinite_of_locallyFinite`). On a hereditarily Lindelöf space it is
enough that almost every point has a neighbourhood of finite measure: the measure may be infinite
on every neighbourhood of the points of a null set.

## Main results

* `MeasureTheory.SigmaFinite.of_ae_finiteAtFilter_nhds`: a measure that is finite at almost every
  point of a hereditarily Lindelöf space is σ-finite.
-/

public section

open Set Topology

/-- On a hereditarily Lindelöf space, a measure for which almost every point has a neighbourhood of
finite measure is σ-finite. Open sets need not be measurable. -/
theorem MeasureTheory.SigmaFinite.of_ae_finiteAtFilter_nhds {X : Type*} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] [MeasurableSpace X] {μ : Measure X}
    (h : ∀ᵐ x ∂μ, μ.FiniteAtFilter (𝓝 x)) : SigmaFinite μ := by
  choose! U hU hμU using fun x (hx : μ.FiniteAtFilter (𝓝 x)) ↦ hx
  obtain ⟨t, htc, htA, hcover⟩ := (HereditarilyLindelofSpace.isLindelof
    {x | μ.FiniteAtFilter (𝓝 x)}).elim_nhds_subcover U hU
  refine Measure.sigmaFinite_of_countable (S := insert {x | μ.FiniteAtFilter (𝓝 x)}ᶜ (U '' t))
    ((htc.image U).insert _) ?_ ?_
  · rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact (ae_iff.1 h).trans_lt ENNReal.zero_lt_top
    · exact hμU x (htA x hx)
  · rw [sUnion_insert, sUnion_image, ← univ_subset_iff, ← compl_union_self]
    exact union_subset_union_right _ hcover
