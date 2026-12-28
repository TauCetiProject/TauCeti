/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort

/-!
# Sublists and appended letters

`List.append_singleton_sublist_iff` finds the last letter of a sublist in the list, at a position
such that the other letters form a sublist of the letters before it.

The recurrence `List.exists_sortedLE_sublist_append_singleton_iff` splits a bounded weakly
increasing sublist according to whether it uses the final letter. It is the word-side recurrence in
Schensted's longest subsequence theorem.
-/

public section

namespace List

variable {α : Type*}

/-- The letters of `s ++ [a]` form a sublist of `l` exactly when `a` occurs in `l` at a position
such that `s` is a sublist of the letters before it. -/
theorem append_singleton_sublist_iff {s l : List α} {a : α} :
    s ++ [a] <+ l ↔ ∃ (i : ℕ) (h : i < l.length), l[i] = a ∧ s <+ l.take i := by
  rw [append_sublist_iff]
  constructor
  · rintro ⟨u, v, rfl, hs, hv⟩
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (singleton_sublist.mp hv)
    exact ⟨u.length + j, by simpa using hj, by simp,
      by rw [take_length_add_append]; exact hs.trans (sublist_append_left u _)⟩
  · rintro ⟨i, h, rfl, hs⟩
    exact ⟨l.take i, l.drop i, (take_append_drop i l).symm, hs,
      singleton_sublist.mpr (by rw [drop_eq_getElem_cons h]; exact mem_cons_self)⟩

variable [Preorder α]

/-- A bounded weakly increasing sublist of length `n + 1` after appending `x` either already
occurs in the original list, or is obtained by appending `x` to an increasing sublist of length
`n` bounded by `x`. -/
theorem exists_sortedLE_sublist_append_singleton_iff (w : List α) (x a : α) (n : ℕ) :
    (∃ s, s <+ w ++ [x] ∧ s.SortedLE ∧ s.length = n + 1 ∧ ∀ y ∈ s, y ≤ a) ↔
      (∃ s, s <+ w ∧ s.SortedLE ∧ s.length = n + 1 ∧ ∀ y ∈ s, y ≤ a) ∨
        (x ≤ a ∧ ∃ s, s <+ w ∧ s.SortedLE ∧ s.length = n ∧ ∀ y ∈ s, y ≤ x) := by
  constructor
  · rintro ⟨s, hs, hsort, hlen, hbound⟩
    obtain ⟨t, u, rfl, ht, hu⟩ := sublist_append_iff.mp hs
    rcases sublist_singleton.mp hu with rfl | rfl
    · exact Or.inl ⟨t, ht, by simpa using hsort, by simpa using hlen, by simpa using hbound⟩
    · exact Or.inr ⟨hbound x (by simp), t, ht, by grind, by simpa using hlen, by grind⟩
  · rintro (⟨s, hs, hsort, hlen, hbound⟩ | ⟨hxa, s, hs, hsort, hlen, hbound⟩)
    · exact ⟨s, sublist_append_of_sublist_left hs, hsort, hlen, hbound⟩
    · exact ⟨s ++ [x], hs.append_right [x], by grind, by simp [hlen], by grind⟩

end List
