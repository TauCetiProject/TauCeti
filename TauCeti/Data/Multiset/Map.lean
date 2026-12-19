/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Filter

/-!
# Submultisets of an image

A submultiset of the image `s.map f` of a multiset is itself the image of a submultiset of `s`
(`Multiset.le_map_iff`). This is the multiset form of `List.sublist_map_iff`: occurrences of
`s.map f` are selected by selecting the occurrences of `s` they come from, even when several of
them have the same image.

When the multiset is a finite set `s`, its two-element submultisets are the pairs of distinct
elements, so the two-element submultisets of `s.val.map f` are the pairs of values of `f` at two
distinct indices in `s` (`Multiset.cons_le_map_val_iff`). A condition on ordered pairs of entries
at distinct indices therefore depends only on the multiset of values of the family.
-/

public section

namespace Multiset

variable {α β : Type*}

/-- A submultiset of `s.map f` is the image of a submultiset of `s`. -/
theorem le_map_iff {f : α → β} {s : Multiset α} {t : Multiset β} :
    t ≤ s.map f ↔ ∃ u ≤ s, t = u.map f := by
  classical
  refine ⟨fun ht => ?_, fun ⟨u, hu, ht⟩ => ht ▸ map_le_map hu⟩
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    rw [Multiset.map_zero] at ht
    exact ⟨0, le_rfl, by rw [Multiset.map_zero, ← Multiset.le_zero]; exact ht⟩
  | cons a s ih =>
    rw [map_cons] at ht
    by_cases ha : f a ∈ t
    · obtain ⟨t, rfl⟩ := exists_cons_of_mem ha
      obtain ⟨u, hu, rfl⟩ := ih ((cons_le_cons_iff _).1 ht)
      exact ⟨a ::ₘ u, (cons_le_cons_iff _).2 hu, by simp⟩
    · obtain ⟨u, hu, rfl⟩ := ih ((le_cons_of_notMem ha).1 ht)
      exact ⟨u, hu.trans (le_cons_self _ _), rfl⟩

/-- **Pairs of entries at distinct indices.** For a family `f` and a finite set of indices `s`,
the two-element multiset `{a, b}` lies below the multiset of values of `f` on `s` exactly when `a`
and `b` are the values of `f` at two distinct indices in `s`. -/
theorem cons_le_map_val_iff {ι : Type*} {s : Finset ι} {f : ι → β} {a b : β} :
    a ::ₘ {b} ≤ s.val.map f ↔ ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i = a ∧ f j = b := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_map.1 (mem_of_le h (mem_cons_self _ _))
    rw [← cons_erase (mem_map_of_mem f hi), cons_le_cons_iff, ← map_erase_of_mem f _ hi,
      singleton_le] at h
    obtain ⟨j, hj, rfl⟩ := mem_map.1 h
    obtain ⟨hji, hj⟩ := s.nodup.mem_erase_iff.1 hj
    exact ⟨i, hi, j, hj, hji.symm, rfl, rfl⟩
  · rintro ⟨i, hi, j, hj, hij, rfl, rfl⟩
    have hle : i ::ₘ {j} ≤ s.val :=
      (le_iff_subset (nodup_cons.2 ⟨by simpa using hij, nodup_singleton j⟩)).2
        (cons_subset.2 ⟨hi, singleton_subset.2 hj⟩)
    simpa using map_le_map (f := f) hle

end Multiset
