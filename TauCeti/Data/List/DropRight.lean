/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.DropRight

/-!
# Last entries of a list and its suffixes

The last `n` entries of `l` form a suffix of `l` (`List.rtake_suffix`) of length
`min n l.length` (`List.length_rtake`). A suffix `l₁` of `l₂` has the same last `n` entries as
`l₂` when `n ≤ l₁.length` (`List.IsSuffix.rtake_eq`).

The suffix `l.rtakeWhile p` is the longest suffix of `l` all of whose entries satisfy `p`
(`List.suffix_rtakeWhile_iff`).
-/

public section

namespace List

variable {α : Type*} {l₁ l₂ : List α} {n : ℕ}

/-- The last `n` entries of `l` are the entries of `l` after the first `l.length - n`. -/
theorem rtake_eq_drop (l : List α) (n : ℕ) : l.rtake n = l.drop (l.length - n) := by
  rw [rtake]

/-- The last `n` entries of `l` form a suffix of `l`. -/
theorem rtake_suffix (l : List α) (n : ℕ) : l.rtake n <:+ l := by
  rw [rtake_eq_drop]
  exact drop_suffix _ _

/-- The list of the last `n` entries of `l` has length `min n l.length`. -/
@[simp]
theorem length_rtake (l : List α) (n : ℕ) : (l.rtake n).length = min n l.length := by
  rw [rtake, length_drop]
  omega

/-- If `l₁` is a suffix of `l₂` and `n ≤ l₁.length`, then `l₂` and `l₁` have the same last `n`
entries. -/
theorem IsSuffix.rtake_eq (h : l₁ <:+ l₂) (hn : n ≤ l₁.length) : l₂.rtake n = l₁.rtake n := by
  obtain ⟨t, rfl⟩ := h
  rw [rtake, rtake, length_append, Nat.add_sub_assoc hn, drop_length_add_append]

/-- The suffixes of `l.rtakeWhile p` are the suffixes of `l` all of whose entries satisfy `p`. -/
theorem suffix_rtakeWhile_iff {p : α → Bool} :
    l₁ <:+ l₂.rtakeWhile p ↔ l₁ <:+ l₂ ∧ ∀ a ∈ l₁, p a := by
  refine ⟨fun h ↦ ⟨h.trans (rtakeWhile_suffix p l₂), fun a ha ↦ mem_rtakeWhile_imp (h.subset ha)⟩,
    ?_⟩
  rintro ⟨⟨t, rfl⟩, h⟩
  rw [rtakeWhile, reverse_append, takeWhile_append_of_pos fun a ha ↦ h a (mem_reverse.1 ha),
    reverse_append, reverse_reverse]
  exact suffix_append _ _

end List
