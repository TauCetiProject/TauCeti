/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Consecutive entries of a list

The lists `u ++ a :: v` and `u ++ a' :: v` differ at most in the position `u.length`, and the lists
`u ++ a :: b :: c :: v` and `u ++ a' :: b' :: c' :: v` differ at most in the three positions
`u.length`, `u.length + 1` and `u.length + 2`. They agree at every other position.

A list with entries `a` and `b` only that starts with `a` and contains `b` later has an `a` followed
immediately by a `b` (`List.exists_cons_eq_append_cons_cons_of_mem`).
-/

public section

namespace List

variable {α : Type*}

/-- Two lists which differ only in the entry following `u` have the same entry at every other
position. -/
theorem getElem?_append_cons_of_ne (u v : List α) (a a' : α) {k : ℕ} (h : k ≠ u.length) :
    (u ++ a :: v)[k]? = (u ++ a' :: v)[k]? := by
  rcases Nat.lt_or_ge k u.length with hk | hk
  · rw [getElem?_append_left hk, getElem?_append_left hk]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [getElem?_append_right hk, getElem?_append_right hk, Nat.add_sub_cancel_left]
    match m, h with
    | m + 1, _ => simp

/-- Two lists which differ only in the three entries following `u` have the same entry at every
other position. -/
theorem getElem?_append_cons_cons_cons_of_ne (u v : List α) (a b c a' b' c' : α) {k : ℕ}
    (h₀ : k ≠ u.length) (h₁ : k ≠ u.length + 1) (h₂ : k ≠ u.length + 2) :
    (u ++ a :: b :: c :: v)[k]? = (u ++ a' :: b' :: c' :: v)[k]? := by
  rcases Nat.lt_or_ge k u.length with hk | hk
  · rw [getElem?_append_left hk, getElem?_append_left hk]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [getElem?_append_right hk, getElem?_append_right hk, Nat.add_sub_cancel_left]
    match m, h₀, h₁, h₂ with
    | m + 3, _, _, _ => simp

/-- If all entries of `l` are `a` or `b`, and `b` is one of them, then `a :: l` has an entry `a`
followed immediately by an entry `b`. -/
theorem exists_cons_eq_append_cons_cons_of_mem {a b : α} {l : List α}
    (hl : ∀ x ∈ l, x = a ∨ x = b) (hb : b ∈ l) : ∃ u v, a :: l = u ++ a :: b :: v := by
  induction l with
  | nil => simp at hb
  | cons x l ih =>
    rcases hl x mem_cons_self with rfl | rfl
    · rcases mem_cons.1 hb with rfl | hb
      · exact ⟨[], l, rfl⟩
      · obtain ⟨u, v, h⟩ := ih (fun y hy ↦ hl y (mem_cons_of_mem _ hy)) hb
        exact ⟨x :: u, v, by rw [h, cons_append]⟩
    · exact ⟨[], l, rfl⟩

end List
