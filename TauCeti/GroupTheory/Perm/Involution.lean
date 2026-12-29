/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

/-!
# Cycle types of involutions

An involution of a finite type is a product of disjoint transpositions, so its cycle type is a
multiset of `2`s (Mathlib's `Equiv.Perm.cycleType_of_pow_prime_eq_one`). This file records the
resulting list of cycle types on at most six letters, and the cycle type of a product of three
disjoint transpositions, the analogue of Mathlib's `Equiv.Perm.cycleType_swap_mul_swap_of_nodup`.

## Main results

* `Equiv.Perm.cycleType_swap_mul_swap_mul_swap_of_nodup`: three disjoint transpositions multiply to
  a permutation of cycle type `{2, 2, 2}`.
* `Equiv.Perm.cycleType_eq_of_sq_eq_one_of_card_le_six`: an involution of at most six letters is
  the identity, a transposition, a double transposition or a triple transposition.
-/

public section

namespace Equiv.Perm

variable {α : Type*}

/-- A product of three disjoint transpositions has cycle type `{2, 2, 2}`. -/
theorem cycleType_swap_mul_swap_mul_swap_of_nodup [DecidableEq α] [Fintype α]
    {x y z t u v : α} (h : [x, y, z, t, u, v].Nodup) :
    (swap x y * swap z t * swap u v).cycleType = {2, 2, 2} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at h
  have hd : Disjoint (swap x y * swap z t) (swap u v) :=
    (disjoint_swap_swap (by simp [*, Ne.symm])).mul_left
      (disjoint_swap_swap (by simp [*, Ne.symm]))
  rw [hd.cycleType_mul, cycleType_swap_mul_swap_of_nodup (by simp [*, Ne.symm]),
    isSwap_iff_cycleType.mp ⟨u, v, by simp [*], rfl⟩]
  simp

/-- An involution of at most six letters is the identity, a transposition, a double transposition
or a triple transposition. -/
theorem cycleType_eq_of_sq_eq_one_of_card_le_six [DecidableEq α] [Fintype α]
    (hα : Fintype.card α ≤ 6) {σ : Perm α} (hσ : σ ^ 2 = 1) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {2, 2, 2} := by
  have h := cycleType_of_pow_prime_eq_one hσ
  have hle := σ.sum_cycleType_le
  rw [h, Multiset.sum_replicate, smul_eq_mul] at hle
  rw [h]
  generalize Multiset.card σ.cycleType = k at hle ⊢
  have hk : k ≤ 3 := by omega
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

end Equiv.Perm
