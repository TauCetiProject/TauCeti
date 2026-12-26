/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Archimedean

/-!
# Unions of decreasing families and their layers

For a decreasing family `T` of sets over a linear order with successors, the layers are the sets
`T i \ T (succ i)`. The layers and the intersection of the family make up its union.

## Main result

* `Antitone.iUnion_eq_iInter_union_iUnion_sdiff_succ`: the union of a decreasing family `T`, for
  instance over `ℤ`, consists of its intersection and the layers `T i \ T (succ i)`.
-/

public section

open Set

/-- Let `T` be a decreasing family of sets over a nonempty linear order in which every element is
reached from every smaller one by finitely many successor steps, such as `ℤ`. Then the union of the
family consists of its intersection and the layers `T i \ T (succ i)`. -/
theorem Antitone.iUnion_eq_iInter_union_iUnion_sdiff_succ {α ι : Type*} [LinearOrder ι]
    [SuccOrder ι] [IsSuccArchimedean ι] [Nonempty ι] {T : ι → Set α} (hT : Antitone T) :
    ⋃ i, T i = (⋂ i, T i) ∪ ⋃ i, T i \ T (Order.succ i) := by
  refine Subset.antisymm (fun p hp => ?_)
    (union_subset iInter_subset_iUnion (iUnion_mono fun _ => sdiff_subset))
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  by_cases h : ∀ j, p ∈ T j → p ∈ T (Order.succ j)
  · exact mem_union_left _ (mem_iInter.2 fun j => (Succ.rec_linear (p := fun j => p ∈ T j)
      (fun j => ⟨h j, fun hj => hT (Order.le_succ j) hj⟩) i j).1 hi)
  · obtain ⟨j, hj⟩ := not_forall.1 h
    exact mem_union_right _ (mem_iUnion.2 ⟨j, Classical.not_imp.1 hj⟩)
