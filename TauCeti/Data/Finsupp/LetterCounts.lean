/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Multiset
import TauCeti.Algebra.FreeMonoid.Content

/-!
# Lists with given letter counts

The letter counts of a list `l` are the sum of the unit steps `Finsupp.single k 1` along `l`. Lists
with given letter counts lift along maps of letters.

## Main results

* `List.sum_map_single_one_eq_iff`: a list has the letter counts `μ` exactly when its multiset is
  `μ.toMultiset`.
* `List.exists_map_eq_of_sum_map_single_one_eq_mapDomain`: a list with the letter counts
  `ν.mapDomain f` is the image under `f` of a list with the letter counts `ν`.
-/

public section

namespace List

/-- A list has the letter counts `μ` exactly when its multiset is that of `μ`: the letter counts are
the content `FreeMonoid.content` of the word. -/
theorem sum_map_single_one_eq_iff {α : Type*} {l : List α} {μ : α →₀ ℕ} :
    (l.map fun k => Finsupp.single k 1).sum = μ ↔ (l : Multiset α) = μ.toMultiset := by
  rw [← FreeMonoid.toList_ofList l, ← FreeMonoid.toAdd_content, ← toAdd_ofAdd μ,
    Multiplicative.toAdd.apply_eq_iff_eq, FreeMonoid.content_eq_ofAdd_iff, toAdd_ofAdd]

/-- A list with the letter counts `ν.mapDomain f` is the image under `f` of a list with the letter
counts `ν`. The map `f` need not be injective. -/
theorem exists_map_eq_of_sum_map_single_one_eq_mapDomain {α β : Type*} {f : α → β} {l : List β}
    {ν : α →₀ ℕ} (hl : (l.map fun k => Finsupp.single k 1).sum = ν.mapDomain f) :
    ∃ l' : List α, l'.map f = l ∧ (l'.map fun k => Finsupp.single k 1).sum = ν := by
  rw [sum_map_single_one_eq_iff, ← Finsupp.toMultiset_map, ← Multiset.coe_toList ν.toMultiset,
    Multiset.map_coe, Multiset.coe_eq_coe] at hl
  obtain ⟨l', rfl, hl'⟩ : Relation.Comp (· = map f ·) (· ~ ·) l ν.toMultiset.toList := by
    rwa [eq_map_comp_perm]
  refine ⟨l', rfl, sum_map_single_one_eq_iff.2 ?_⟩
  rw [Multiset.coe_eq_coe.2 hl', Multiset.coe_toList]

end List
