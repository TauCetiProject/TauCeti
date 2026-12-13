/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.DropRight

/-!
# Last entries of a list and its suffixes

A suffix `l₁` of `l₂` has the same last `n` entries as `l₂` when `n ≤ l₁.length`
(`List.IsSuffix.rtake_eq`).
-/

public section

namespace List

variable {α : Type*} {l₁ l₂ : List α} {n : ℕ}

/-- If `l₁` is a suffix of `l₂` and `n ≤ l₁.length`, then `l₂` and `l₁` have the same last `n`
entries. -/
theorem IsSuffix.rtake_eq (h : l₁ <:+ l₂) (hn : n ≤ l₁.length) : l₂.rtake n = l₁.rtake n := by
  obtain ⟨t, rfl⟩ := h
  rw [rtake, rtake, length_append, Nat.add_sub_assoc hn, drop_length_add_append]

end List
