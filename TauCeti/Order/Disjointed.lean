/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Disjointed

/-!
# Disjointing a countable family of sets

Mathlib's `disjointed` makes a family of sets indexed by `ℕ` pairwise disjoint without changing
its union (`iUnion_disjointed`). A family `S` indexed by a countable type `ι` is first reindexed
into `ℕ` along an injection `e : ι → ℕ`, placing `S y` at `e y` and the empty set off the range of
`e`. `Function.Injective.iUnion_disjointed_iUnion_eq` says that the members of the disjointed
reindexed family at the indices `e y` still cover `⋃ y, S y`.
-/

public section

open Set

/-- **Disjointing a family reindexed into `ℕ` keeps its union.** Reindex a family of sets `S`
along an injection `e : ι → ℕ`, placing `S y` at `e y` and the empty set off the range of `e`.
Then the members of its `disjointed` family at the indices `e y` cover `⋃ y, S y`. -/
theorem Function.Injective.iUnion_disjointed_iUnion_eq {ι α : Type*} {e : ι → ℕ}
    (he : Function.Injective e) (S : ι → Set α) :
    ⋃ y, disjointed (fun k ↦ ⋃ (y' : ι) (_ : e y' = k), S y') (e y) = ⋃ y, S y := by
  have hS (y : ι) : ⋃ (y' : ι) (_ : e y' = e y), S y' = S y := by
    simp only [he.eq_iff, iUnion_iUnion_eq_left]
  refine subset_antisymm (iUnion_mono fun y ↦ hS y ▸ disjointed_subset _ _) fun x hx ↦ ?_
  have hxO : x ∈ ⋃ k, ⋃ (y' : ι) (_ : e y' = k), S y' := by
    obtain ⟨y, hy⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e y, by rwa [hS]⟩
  rw [← iUnion_disjointed] at hxO
  obtain ⟨k, hk⟩ := mem_iUnion.1 hxO
  obtain ⟨y, rfl, -⟩ : ∃ y : ι, ∃ _ : e y = k, x ∈ S y := by
    simpa only [mem_iUnion] using disjointed_subset _ k hk
  exact mem_iUnion.2 ⟨y, hk⟩
