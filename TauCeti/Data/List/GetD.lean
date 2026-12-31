/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Nat
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.Data.Set.Image
import TauCeti.Data.List.TakeDrop

/-!
# Entries of a list read with a default

An entry of a list read with `List.getD` is an entry of the list or the default, so it has every
property shared by them (`List.getD_of_forall_mem`), and a list that does not contain the default is
determined by its entries read with `List.getD`. A list of lists, read with `List.getD` and the
empty list as default, has every entry of each of its rows among the entries of its flattening. The
entries at given indices of a concatenation, of a list with a head and of an image list are
described by `List.image_getD_append_left`, `List.image_getD_append_right_Icc`,
`List.image_getD_cons_Icc` and `List.image_getD_map`.

In a list sorted in decreasing order and read with a default `d`, the entry at index `k` is at
least a level `r` with `¬ r ≤ d` exactly when more than `k` entries are at least `r`
(`List.le_getD_iff_lt_length_filter`).

Two lists can be interleaved by parity up to a fixed length `m`, padding missing entries with a
default `d` (`List.interleaveGetD`). Unlike Batteries' `List.interleave`, which keeps the
uninterleaved tail of the longer list, `List.interleaveGetD` always produces a list of length `m`
and reads even positions from the first list and odd positions from the second.
-/

public section

namespace List

variable {α : Type*}

/-- The entry `l.getD i d` is an entry of `l`, or the default `d` when `i` is past the end. -/
theorem getD_mem_or_eq_default (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · exact .inl (getD_eq_getElem l d hi ▸ getElem_mem hi)
  · exact .inr (getD_eq_default l d hi)

/-- A property of the default `d` and of all entries of `l` holds for the entry `l.getD i d`. -/
theorem getD_of_forall_mem {P : α → Prop} {l : List α} {d : α} (hd : P d) (h : ∀ a ∈ l, P a)
    (i : ℕ) : P (l.getD i d) :=
  (getD_mem_or_eq_default l i d).elim (h _) fun hi ↦ hi.symm ▸ hd

/-- Two lists that do not contain the default `d` are equal as soon as they have the same entries
read with `List.getD`. No hypothesis on their lengths is needed. -/
theorem eq_of_forall_getD_eq {l₁ l₂ : List α} {d : α} (h₁ : d ∉ l₁) (h₂ : d ∉ l₂)
    (h : ∀ i, l₁.getD i d = l₂.getD i d) : l₁ = l₂ := by
  refine ext_getElem? fun i => ?_
  have hi := h i
  rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD] at hi
  -- If only one list has an entry at `i`, then that entry is `d`, which is excluded.
  cases ha : l₁[i]? <;> cases hb : l₂[i]? <;>
    simp only [ha, hb, Option.getD_none, Option.getD_some] at hi
  · rfl
  · exact absurd (hi ▸ mem_of_getElem? hb) h₂
  · exact absurd (hi ▸ mem_of_getElem? ha) h₁
  · rw [hi]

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
  by_cases hk : k < l.length
  · have hp : l.Pairwise fun a b ↦ decide (r ≤ b) → decide (r ≤ a) :=
      hl.imp fun hab hb ↦ by simpa using (of_decide_eq_true hb).trans hab
    rw [getD_eq_getElem l d hk, ← countP_eq_length_filter, lt_countP_iff_getElem hp hk,
      decide_eq_true_iff]
  · rw [getD_eq_default l d (le_of_not_gt hk)]
    exact iff_of_false hd (not_lt_of_ge ((length_filter_le _ _).trans (le_of_not_gt hk)))

/-- The entries of `l₁ ++ l₂` at indices of `l₁` are the entries of `l₁` at these indices. -/
theorem image_getD_append_left {l₁ : List α} {s : Set ℕ} (hs : ∀ k ∈ s, k < l₁.length)
    (l₂ : List α) (d : α) :
    ((l₁ ++ l₂).getD · d) '' s = (l₁.getD · d) '' s :=
  Set.image_congr fun k hk ↦ getD_append _ _ _ _ (hs k hk)

/-- The entries of `l₁ ++ l₂` at an interval of indices past `l₁` are the entries of `l₂` at the
interval shifted by the length of `l₁`. -/
theorem image_getD_append_right_Icc (l₁ l₂ : List α) (d : α) (a b : ℕ) :
    ((l₁ ++ l₂).getD · d) '' Set.Icc (l₁.length + a) (l₁.length + b) =
      (l₂.getD · d) '' Set.Icc a b := by
  rw [← Set.image_const_add_Icc, Set.image_image]
  exact Set.image_congr fun k _ ↦ by
    rw [getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The entries of `x :: l` at an interval of indices past the head are the entries of `l` at the
interval shifted by one. -/
theorem image_getD_cons_Icc (x : α) (l : List α) (d : α) (a b : ℕ) :
    ((x :: l).getD · d) '' Set.Icc (a + 1) (b + 1) = (l.getD · d) '' Set.Icc a b := by
  simpa [Nat.add_comm] using image_getD_append_right_Icc [x] l d a b

/-- The entries of `l.map f` at indices of `l` are the images by `f` of the entries of `l` at these
indices, whatever the defaults. -/
theorem image_getD_map {β : Type*} {l : List α} {s : Set ℕ} (hs : ∀ k ∈ s, k < l.length)
    (f : α → β) (d : α) (e : β) :
    ((l.map f).getD · e) '' s = f '' ((l.getD · d) '' s) := by
  rw [Set.image_image]
  exact Set.image_congr fun k hk ↦ by simp [getD_eq_getElem?_getD, getElem?_eq_getElem (hs k hk)]

/-- Interleave two lists by parity up to length `m`, placing `l₁` at even indices, `l₂` at odd
indices, and padding missing entries with `d`. Unlike Batteries' `List.interleave`, the result
always has length `m`. -/
def interleaveGetD (l₁ l₂ : List α) (m : ℕ) (d : α) : List α :=
  (range m).map fun z => if z % 2 = 0 then l₁.getD (z / 2) d else l₂.getD (z / 2) d

/-- The length of `l₁.interleaveGetD l₂ m d` is `m`. -/
@[simp]
theorem length_interleaveGetD (l₁ l₂ : List α) (m : ℕ) (d : α) :
    (l₁.interleaveGetD l₂ m d).length = m := by
  simp [interleaveGetD]

/-- Interleaving to length `0` yields the empty list. -/
@[simp]
theorem interleaveGetD_zero (l₁ l₂ : List α) (d : α) :
    l₁.interleaveGetD l₂ 0 d = [] := by
  simp [interleaveGetD]

/-- Coordinatewise characterization of `List.interleaveGetD`. -/
theorem getElem_interleaveGetD (l₁ l₂ : List α) (m : ℕ) (d : α) {z : ℕ}
    (hz : z < (l₁.interleaveGetD l₂ m d).length) :
    (l₁.interleaveGetD l₂ m d)[z] =
      if z % 2 = 0 then l₁.getD (z / 2) d else l₂.getD (z / 2) d := by
  simp [interleaveGetD]

/-- Optional lookup characterization of `List.interleaveGetD`. -/
theorem getElem?_interleaveGetD (l₁ l₂ : List α) (m : ℕ) (d : α) (z : ℕ) :
    (l₁.interleaveGetD l₂ m d)[z]? =
      if z < m then some (if z % 2 = 0 then l₁.getD (z / 2) d else l₂.getD (z / 2) d)
      else none := by
  by_cases hz : z < m
  · simp [interleaveGetD, hz]
  · simp [interleaveGetD, hz]

/-- Even entries of `l₁.interleaveGetD l₂ m d` read from `l₁` with default `d`. -/
@[simp]
theorem getElem_interleaveGetD_two_mul (l₁ l₂ : List α) (m : ℕ) (d : α) {i : ℕ}
    (hi : 2 * i < (l₁.interleaveGetD l₂ m d).length) :
    (l₁.interleaveGetD l₂ m d)[2 * i] = l₁.getD i d := by
  rw [getElem_interleaveGetD l₁ l₂ m d hi]
  simp

/-- Odd entries of `l₁.interleaveGetD l₂ m d` read from `l₂` with default `d`. -/
@[simp]
theorem getElem_interleaveGetD_two_mul_add_one (l₁ l₂ : List α) (m : ℕ) (d : α) {i : ℕ}
    (hi : 2 * i + 1 < (l₁.interleaveGetD l₂ m d).length) :
    (l₁.interleaveGetD l₂ m d)[2 * i + 1] = l₂.getD i d := by
  rw [getElem_interleaveGetD l₁ l₂ m d hi]
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [hdiv]

end List
