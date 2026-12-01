/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD

/-!
# Entries of a list read with a default

A list of lists, read with `List.getD` and the empty list as default, has every entry of each of
its rows among the entries of its flattening (`List.mem_flatten_of_mem_getD`). Reading the `k`-th
entry of `l.drop 1 ++ [d]` agrees with `l.getD (k + 1) d`
(`List.getElem_drop_one_append_singleton`).
-/

public section

namespace List

variable {α : Type*}

/-- An entry of row `i` of a list of rows is an entry of the list. Rows beyond the last one are
read as empty. -/
theorem mem_flatten_of_mem_getD {rows : List (List α)} {i : ℕ} {x : α}
    (hx : x ∈ rows.getD i []) : x ∈ rows.flatten := by
  rw [getD_eq_getElem?_getD] at hx
  cases hi : rows[i]? with
  | none => simp [hi] at hx
  | some row => exact mem_flatten.mpr ⟨row, mem_of_getElem? hi, by simpa [hi] using hx⟩

/-- Reading the `k`-th entry of `l.drop 1 ++ [d]` agrees with `l.getD (k + 1) d`. -/
theorem getElem_drop_one_append_singleton (l : List α) (d : α) {k : ℕ}
    (hk : k < (l.drop 1 ++ [d]).length) :
    (l.drop 1 ++ [d])[k] = l.getD (k + 1) d := by
  rw [getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge (k + 1) l.length with hk1 | hk1
  · have hlt_drop : k < (l.drop 1).length := by simp; omega
    rw [getElem_append_left hlt_drop, getElem_drop, getElem?_eq_getElem hk1, Option.getD_some]
    congr 1; omega
  · rw [getElem_append_right (by simp at hk ⊢; omega)]
    simp [getElem?_eq_none hk1]

end List
