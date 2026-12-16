/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.IntervalCases

/-!
# Multisets of pairs with a given weighted sum

The degrees `fᵢ` and multiplicities `eᵢ` of the factors in a factorization of total degree `n`
form a multiset of pairs of positive integers with `∑ fᵢ eᵢ = n`. This file lists these multisets
for `n = 3`. They are the possible factorization types of a cubic polynomial or a binary cubic
form, and the possible decomposition types (residue degree, ramification index) of a prime in a
cubic extension.

## Main results

* `Multiset.eq_or_of_sum_map_mul_eq_three`: the five multisets of pairs of positive integers
  with `∑ fᵢ eᵢ = 3`.
-/

public section

namespace Multiset

/-- A multiset of pairs of positive integers `(f, e)` with `∑ f e = 3` is one of
`{(1, 1), (1, 1), (1, 1)}`, `{(1, 1), (2, 1)}`, `{(3, 1)}`, `{(1, 2), (1, 1)}` and `{(1, 3)}`. -/
theorem eq_or_of_sum_map_mul_eq_three {s : Multiset (ℕ × ℕ)}
    (h₁ : ∀ x ∈ s, 0 < x.1) (h₂ : ∀ x ∈ s, 0 < x.2) (hs : (s.map fun x ↦ x.1 * x.2).sum = 3) :
    s = {(1, 1), (1, 1), (1, 1)} ∨ s = {(1, 1), (2, 1)} ∨ s = {(3, 1)} ∨
      s = {(1, 2), (1, 1)} ∨ s = {(1, 3)} := by
  obtain ⟨l, rfl⟩ : ∃ l : List (ℕ × ℕ), (l : Multiset (ℕ × ℕ)) = s := Quot.exists_rep s
  simp only [Multiset.mem_coe, Multiset.map_coe, Multiset.sum_coe] at h₁ h₂ hs
  -- Each pair has `f e ≤ 3`, so it is one of five pairs.
  have key : ∀ x ∈ l, x = (1, 1) ∨ x = (1, 2) ∨ x = (2, 1) ∨ x = (1, 3) ∨ x = (3, 1) := by
    rintro ⟨a, b⟩ hx
    have ha := h₁ _ hx
    have hb := h₂ _ hx
    have hle : a * b ≤ 3 :=
      hs ▸ List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : ℕ × ℕ ↦ x.1 * x.2) hx)
    have ha3 : a ≤ 3 := (Nat.le_mul_of_pos_right a hb).trans hle
    have hb3 : b ≤ 3 := (Nat.le_mul_of_pos_left b ha).trans hle
    simp only at ha hb hle
    interval_cases a <;> interval_cases b <;> simp_all
  -- Each pair has `f e ≥ 1`, so there are at most three of them.
  have hlen : l.length ≤ 3 := by
    simpa only [List.length_map, hs] using List.length_le_sum_of_one_le
      (l.map fun x ↦ x.1 * x.2)
      (List.forall_mem_map.mpr fun x hx ↦ Nat.mul_pos (h₁ x hx) (h₂ x hx))
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩
  · simp at hs
  · rcases key x (by simp) with rfl | rfl | rfl | rfl | rfl <;> first | decide | simp at hs
  · rcases key x (by simp) with rfl | rfl | rfl | rfl | rfl <;>
      rcases key y (by simp) with rfl | rfl | rfl | rfl | rfl <;> first | decide | simp at hs
  · rcases key x (by simp) with rfl | rfl | rfl | rfl | rfl <;>
      rcases key y (by simp) with rfl | rfl | rfl | rfl | rfl <;>
      rcases key z (by simp) with rfl | rfl | rfl | rfl | rfl <;> first | decide | simp at hs
  · simp only [List.length_cons] at hlen
    omega

end Multiset
