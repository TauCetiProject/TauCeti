/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Splitting a list at matches of a Boolean predicate

A list with at least one entry satisfying a Boolean predicate `p` splits at the first such entry
(`List.exists_split_of_countP_pos`), and a list with at least two such entries splits at its first
two matches (`List.exists_two_split_of_two_le_countP`). A nonempty list whose last entry satisfies
`p` has such an entry (`List.countP_pos_of_forall_mem_getLast?`). Bounding the lengths of all blocks
without a match bounds the total length in terms of the number of matches
(`List.length_add_one_le_of_infix_countP_eq_zero`).
-/

public section

namespace List

/-- A nonempty list whose last entry satisfies `p` has an entry satisfying `p`. -/
theorem countP_pos_of_forall_mem_getLast? {α : Type*} {p : α → Bool} {l : List α}
    (hl : ∀ z ∈ l.getLast?, p z = true) (hne : l ≠ []) : 0 < l.countP p :=
  countP_pos_iff.2 ⟨_, getLast_mem hne, hl _ (getLast_mem_getLast? hne)⟩

/-- A list in which at least one entry satisfies `p` splits at its first matching entry. -/
theorem exists_split_of_countP_pos {α : Type*} {p : α → Bool} {l : List α} (h : 0 < l.countP p) :
    ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ p a = true ∧ l₁.countP p = 0 := by
  have ⟨x, hx, hpx⟩ := List.countP_pos_iff.1 h
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (List.find?_eq_none.not.2 fun h => h x hx hpx)
  obtain ⟨hpa, l₁, l₂, rfl, hl₁⟩ := List.find?_eq_some_iff_append.1 ha
  exact ⟨l₁, a, l₂, rfl, hpa, List.countP_eq_zero.2 fun y hy => by simpa using hl₁ y hy⟩

/-- A list in which at least two entries satisfy `p` splits at its first two matching entries. -/
theorem exists_two_split_of_two_le_countP {α : Type*} {p : α → Bool} {l : List α}
    (h : 2 ≤ l.countP p) :
    ∃ l₁ a₁ l₂ a₂ l₃, l = l₁ ++ a₁ :: (l₂ ++ a₂ :: l₃) ∧
      p a₁ = true ∧ p a₂ = true ∧ l₁.countP p = 0 ∧ l₂.countP p = 0 := by
  obtain ⟨l₁, a₁, rest, rfl, ha₁, h₁⟩ := exists_split_of_countP_pos (by omega : 0 < l.countP p)
  have hrest : 0 < rest.countP p := by
    rw [countP_append, countP_cons, h₁, ha₁] at h
    simp only [ite_true] at h
    omega
  obtain ⟨l₂, a₂, l₃, rfl, ha₂, h₂⟩ := exists_split_of_countP_pos hrest
  exact ⟨l₁, a₁, l₂, a₂, l₃, rfl, ha₁, ha₂, h₁, h₂⟩

/-- If every contiguous block without a match has length at most `h`, the total length is bounded
by the number of matches plus `h` for each gap, including the two ends. -/
theorem length_add_one_le_of_infix_countP_eq_zero {α : Type*} {p : α → Bool} {l : List α} {h : ℕ}
    (hgap : ∀ s : List α, s <:+: l → s.countP p = 0 → s.length ≤ h) :
    l.length + 1 ≤ (l.countP p + 1) * (h + 1) := by
  induction n : l.countP p generalizing l with
  | zero =>
    simpa using Nat.add_le_add_right (hgap l (by simp) n) 1
  | succ k ih =>
    obtain ⟨u, a, v, rfl, ha, hu⟩ := exists_split_of_countP_pos (p := p) (l := l) (by omega)
    have hpre := hgap u infix_append_left hu
    have hv : v.countP p = k := by
      simpa [countP_cons, hu, ha] using n
    have hrest := ih (l := v) (fun s hs => hgap s (infix_append_of_infix_right
      (infix_cons hs))) hv
    rw [Nat.succ_mul, length_append, length_cons]
    omega

end List
