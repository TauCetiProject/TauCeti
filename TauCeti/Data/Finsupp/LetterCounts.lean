/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Multiset

/-!
# Lists with given letter counts

The letter counts of a list `l` are the sum of the unit steps `Finsupp.single k 1` along `l`. Every
exponent vector is the vector of letter counts of a list, and lists with given letter counts lift
along maps of letters.

## Main results

* `Finsupp.sum_map_single_one_toList_toMultiset`: the letter counts of the list of the multiset of
  `e` are `e`.
* `List.exists_map_eq_of_sum_map_single_one_eq_mapDomain`: a list with the letter counts
  `ν.mapDomain f` is the image under `f` of a list with the letter counts `ν`.
-/

public section

/-- The list of the multiset of an exponent vector has that vector as its letter counts. -/
theorem Finsupp.sum_map_single_one_toList_toMultiset {α : Type*} (e : α →₀ ℕ) :
    (e.toMultiset.toList.map fun a ↦ single a 1).sum = e := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList, sum_map_toMultiset]
  simp

namespace List

/-- A list with the letter counts `ν.mapDomain f` is the image under `f` of a list with the letter
counts `ν`. The map `f` need not be injective. -/
theorem exists_map_eq_of_sum_map_single_one_eq_mapDomain {α β : Type*} {f : α → β} {l : List β}
    {ν : α →₀ ℕ} (hl : (l.map fun k => Finsupp.single k 1).sum = ν.mapDomain f) :
    ∃ l' : List α, l'.map f = l ∧ (l'.map fun k => Finsupp.single k 1).sum = ν := by
  classical
  have hu := ν.sum_map_single_one_toList_toMultiset
  -- The lists `l` and `u.map f` have the same letter counts, so they are permutations.
  have hperm : l ~ ν.toMultiset.toList.map f := perm_iff_count.2 fun b => by
    have h : (l.map fun k => Finsupp.single k 1).sum =
        ((ν.toMultiset.toList.map f).map fun k => Finsupp.single k 1).sum := by
      rw [hl]
      nth_rw 1 [← hu]
      rw [← Finsupp.mapDomain.addMonoidHom_apply, map_list_sum, map_map, map_map]
      simp [Function.comp_def]
    simpa only [sum_map_single_one_apply, Nat.cast_id] using DFunLike.congr_fun h b
  obtain ⟨l', rfl, hl'⟩ : Relation.Comp (· = map f ·) (· ~ ·) l ν.toMultiset.toList := by
    rwa [eq_map_comp_perm]
  exact ⟨l', rfl, (hl'.map _).sum_eq.trans hu⟩

end List
