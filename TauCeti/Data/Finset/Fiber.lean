/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Subsets with prescribed fibre sizes

Given a finset `t`, a map `g` and a target size `d b` for each fibre `{i ∈ t | g i = b}` that is
at most the size of that fibre, choosing `d b` elements in each fibre gives a subset `s ⊆ t` with
exactly `d b` elements over each `b`. This realizes a sub-multiset of the multiset of values of
`g` on `t` by a set of indices; for instance, a multiset of eigenvalues counted with multiplicity
dominated by the eigenvalue list is the list of eigenvalues over some set of indices.

## Main results

* `Finset.exists_subset_card_filter_eq`: a subset of `t` with `d b` elements in the fibre of `g`
  over each `b`, when `d b` is at most the size of the fibre of `t`.
-/

public section

namespace Finset

/-- **Prescribed fibre sizes.** If, for every `b`, `d b` is at most the number of elements of `t`
in the fibre of `g` over `b`, then some `s ⊆ t` has exactly `d b` elements in each fibre. -/
theorem exists_subset_card_filter_eq {ι β : Type*} [DecidableEq β] {t : Finset ι} {g : ι → β}
    {d : β → ℕ} (hd : ∀ b, d b ≤ #{i ∈ t | g i = b}) :
    ∃ s ⊆ t, ∀ b, #{i ∈ s | g i = b} = d b := by
  classical
  choose u hut hu using fun b ↦ exists_subset_card_eq (hd b)
  have hmem {b : β} {i : ι} (hi : i ∈ u b) : i ∈ t ∧ g i = b := mem_filter.1 (hut b hi)
  refine ⟨(t.image g).biUnion u, biUnion_subset.2 fun b _ i hi ↦ (hmem hi).1, fun b ↦ ?_⟩
  rw [← hu b]
  congr 1
  ext i
  simp only [mem_filter, mem_biUnion, mem_image]
  constructor
  · rintro ⟨⟨b', -, hi⟩, hgi⟩
    obtain rfl : b' = b := (hmem hi).2.symm.trans hgi
    exact hi
  · intro hi
    exact ⟨⟨b, ⟨i, hmem hi⟩, hi⟩, (hmem hi).2⟩

end Finset
