/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Data.Set.Countable

/-!
# Disjointing a countable family of measurable sets

Mathlib's `disjointed` turns a sequence of sets indexed by `ℕ` (or a locally finite order) into
pairwise disjoint sets with the same union. This file does the same for a family `S z` indexed by
an arbitrary countable set `T` of indices: order `T` by an injection into `ℕ` and keep from each
`S z` the points outside the `S z'` of its predecessors. The pieces are measurable when the `S z`
are, and whether a point lies in a piece depends only on which of the `S z'` contain it. So a map
`f` with `f ⁻¹' S z' = S z'` for every `z'` preserves each piece; in particular, the pieces are
invariant under a group action leaving every `S z'` invariant.

## Main results

* `Set.Countable.exists_measurableSet_pairwiseDisjoint_biUnion_eq`: a countable family of
  measurable sets has measurable, pairwise disjoint subsets with the same union, cut out by the
  memberships in the family.
-/

public section

open Set

/-- **Disjointing a countable family of measurable sets.** For a family `S z` of measurable sets
indexed by a countable set `T`, there are measurable sets `A z ⊆ S z`, pairwise disjoint on `T`,
whose union over `T` is that of the `S z`. Moreover, whether `x ∈ A z` depends only on which of the
`S z'`, `z' ∈ T`, contain `x`. So every map `f` with `f ⁻¹' S z' = S z'` for all `z' ∈ T` satisfies
`f ⁻¹' A z = A z` for every `z`; in particular, a group action leaves each `A z` invariant if it
leaves every `S z'`, `z' ∈ T`, invariant. -/
theorem Set.Countable.exists_measurableSet_pairwiseDisjoint_biUnion_eq {ι α : Type*}
    [MeasurableSpace α] {T : Set ι} (hT : T.Countable) {S : ι → Set α}
    (hS : ∀ z ∈ T, MeasurableSet (S z)) :
    ∃ A : ι → Set α, (∀ z, A z ⊆ S z) ∧ (∀ z, MeasurableSet (A z)) ∧ T.PairwiseDisjoint A ∧
      ⋃ z ∈ T, A z = ⋃ z ∈ T, S z ∧
      ∀ z x y, (∀ z' ∈ T, x ∈ S z' ↔ y ∈ S z') → (x ∈ A z ↔ y ∈ A z) := by
  obtain ⟨e, he⟩ := countable_iff_exists_injOn.1 hT
  refine ⟨fun z ↦ {x | z ∈ T ∧ x ∈ S z ∧ ∀ z' ∈ T, e z' < e z → x ∉ S z'},
    fun _ _ hx ↦ hx.2.1, fun z ↦ ?_, ?_, ?_, fun z x y hxy ↦ ?_⟩
  · beta_reduce
    by_cases hz : z ∈ T
    · have hA : {x | z ∈ T ∧ x ∈ S z ∧ ∀ z' ∈ T, e z' < e z → x ∉ S z'} =
          S z ∩ ⋂ z' ∈ T ∩ {z' | e z' < e z}, (S z')ᶜ := by
        ext x
        simp [hz]
      rw [hA]
      exact (hS z hz).inter (MeasurableSet.biInter (hT.mono inter_subset_left)
        fun z' hz' ↦ (hS z' hz'.1).compl)
    · have hA : {x | z ∈ T ∧ x ∈ S z ∧ ∀ z' ∈ T, e z' < e z → x ∉ S z'} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hz hx.1
      rw [hA]
      exact MeasurableSet.empty
  · intro z hz z' hz' hne
    rcases lt_or_gt_of_ne (he.ne hz hz' hne) with hlt | hlt
    · exact disjoint_left.2 fun x hx hx' ↦ hx'.2.2 z hz hlt hx.2.1
    · exact disjoint_left.2 fun x hx hx' ↦ hx.2.2 z' hz' hlt hx'.2.1
  -- A point lies in the piece of the first set of the family containing it.
  · refine subset_antisymm (biUnion_mono subset_rfl fun _ _ _ hx ↦ hx.2.1) fun x hx ↦ ?_
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
    classical
    have hex : ∃ m, ∃ z ∈ T, e z = m ∧ x ∈ S z := ⟨_, z, hz, rfl, hxz⟩
    obtain ⟨z₀, hz₀, he₀, hx₀⟩ := Nat.find_spec hex
    refine mem_iUnion₂.2 ⟨z₀, hz₀, hz₀, hx₀, fun z' hz' hlt hxz' ↦ ?_⟩
    exact Nat.find_min hex (by rw [← he₀]; exact hlt) ⟨z', hz', rfl, hxz'⟩
  · simp only [mem_ofPred_eq]
    exact and_congr_right fun hz ↦ and_congr (hxy z hz)
      (forall₂_congr fun z' hz' ↦ imp_congr_right fun _ ↦ not_congr (hxy z' hz'))
