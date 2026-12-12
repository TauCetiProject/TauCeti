/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD

/-!
# Entries of a row read with a default

An entry of a list read with `List.getD` is an entry of the list or the default. A list of lists,
read with `List.getD` and the empty list as default, has every entry of each of its rows among the
entries of its flattening.
-/

public section

namespace List

variable {α : Type*}

/-- The entry `l.getD i d` is an entry of `l`, or the default `d` when `i` is past the end. -/
theorem getD_mem_or_eq_default (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · exact .inl (getD_eq_getElem l d hi ▸ getElem_mem hi)
  · exact .inr (getD_eq_default l d hi)

/-- An entry of row `i` of a list of rows is an entry of the list. Rows beyond the last one are
read as empty. -/
theorem mem_flatten_of_mem_getD {rows : List (List α)} {i : ℕ} {x : α}
    (hx : x ∈ rows.getD i []) : x ∈ rows.flatten := by
  rw [getD_eq_getElem?_getD] at hx
  cases hi : rows[i]? with
  | none => simp [hi] at hx
  | some row => exact mem_flatten.mpr ⟨row, mem_of_getElem? hi, by simpa [hi] using hx⟩

end List
