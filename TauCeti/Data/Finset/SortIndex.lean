/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort

/-!
# The position of an element in a sorted finite set

`Finset.getElem?_sort_card_filter`: in the list `s.sort r` of the elements of a finite set `s` in
the order `r`, the element `a ∈ s` stands at the index `#{b ∈ s | r b a ∧ b ≠ a}`, counted from `0`.
-/

public section

namespace Finset

variable {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r]
  [Std.Total r] [DecidableEq α]

/-- In the list of the elements of `s` sorted by `r`, the element `a` stands at the index given by
the number of elements of `s` strictly before it. -/
theorem getElem?_sort_card_filter {s : Finset α} {a : α} (ha : a ∈ s) :
    (s.sort r)[#{b ∈ s | r b a ∧ b ≠ a}]? = some a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((mem_sort r).2 ha)
  have hnd := sort_nodup s r
  have h : ({b ∈ s | r b (s.sort r)[i] ∧ b ≠ (s.sort r)[i]} : Finset α) =
      ((s.sort r).take i).toFinset := by
    ext b
    rw [mem_filter, ← mem_sort r, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hb, hba, hne⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
      refine ⟨j, lt_min (lt_of_not_ge fun hij => hne ?_) hj, rfl⟩
      rcases hij.eq_or_lt with rfl | hij
      · rfl
      · exact antisymm_of r hba (List.pairwise_iff_getElem.1 (pairwise_sort s r) i j hi hj hij)
    · rintro ⟨j, hj, rfl⟩
      have hji := (lt_min_iff.1 hj).1
      exact ⟨List.getElem_mem _, List.pairwise_iff_getElem.1 (pairwise_sort s r) j i _ hi hji,
        fun h => hji.ne ((hnd.getElem_inj_iff).1 h)⟩
  rw [h, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take,
    min_eq_left hi.le, List.getElem?_eq_getElem hi]

end Finset
