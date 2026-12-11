/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD
public import Mathlib.Order.Defs.PartialOrder

/-!
# Entries of a list read with a default

A list of lists, read with `List.getD` and the empty list as default, has every entry of each of
its rows among the entries of its flattening.

In a list sorted in decreasing order and read with a default `d`, the entry at index `k` is at
least a level `r` with `¬ r ≤ d` exactly when more than `k` entries are at least `r`
(`List.le_getD_iff_lt_length_filter`): the `k`-th largest entry, padded with `d`, is determined
by the counts of the entries above each level.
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

/-- In a list sorted in decreasing order, read with a default `d` with `¬ r ≤ d`, the entry at
index `k` is at least `r` exactly when more than `k` entries are at least `r`. -/
theorem le_getD_iff_lt_length_filter [Preorder α] [DecidableLE α] {l : List α}
    (hl : l.Pairwise (· ≥ ·)) {d r : α} (hd : ¬ r ≤ d) (k : ℕ) :
    r ≤ l.getD k d ↔ k < (l.filter (r ≤ ·)).length := by
  induction l generalizing k with
  | nil => simp [hd]
  | cons a l ih =>
    rw [pairwise_cons] at hl
    by_cases ha : r ≤ a
    · cases k with
      | zero => simp [ha]
      | succ k => simpa [ha] using ih hl.2 k
    · have hf : l.filter (r ≤ ·) = [] :=
        filter_eq_nil_iff.2 fun b hb ↦ by simpa using fun hrb ↦ ha (le_trans hrb (hl.1 b hb))
      cases k with
      | zero => simp [ha, hf]
      | succ k => simpa [ha, hf] using ih hl.2 k

end List
