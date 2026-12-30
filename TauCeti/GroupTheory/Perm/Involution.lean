/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Partition
import Mathlib.Tactic.IntervalCases
import TauCeti.Data.Multiset.Replicate

/-!
# Cycle types of involutions

An involution of a finite type is a product of disjoint transpositions, so its cycle type is a
multiset of `2`s (Mathlib's `Equiv.Perm.cycleType_of_pow_prime_eq_one`). This file records the
resulting list of cycle types on at most six letters, and the cycle type of a product of three
disjoint transpositions, the analogue of Mathlib's `Equiv.Perm.cycleType_swap_mul_swap_of_nodup`.
With the fixed points counted as parts equal to `1`, the cycle type of an involution, and more
generally of a permutation `σ` with `σ ^ p = 1` for a prime `p`, is determined by the number of its
fixed points.

## Main results

* `Equiv.Perm.cycleType_swap_mul_swap_mul_swap_of_nodup`: three disjoint transpositions multiply to
  a permutation of cycle type `{2, 2, 2}`.
* `Equiv.Perm.cycleType_eq_of_sq_eq_one_of_card_le_six`: an involution of at most six letters is
  the identity, a transposition, a double transposition or a triple transposition.
* `Equiv.Perm.fullCycleType_of_pow_prime_eq_one`: if `σ ^ p = 1` for a prime `p`, and `σ` has `f`
  fixed points among `n` letters, then it has `f` cycles of length `1` and `(n - f) / p` cycles of
  length `p`.
-/

public section

open Finset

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

/-- **The cycle type of a permutation of prime exponent, fixed points included.** If `σ ^ p = 1` for
a prime `p`, then `σ` has a cycle of length `1` for each of its fixed points, and its other cycles
have length `p`. -/
theorem fullCycleType_of_pow_prime_eq_one [DecidableEq α] [Fintype α] {p : ℕ} [Fact p.Prime]
    {σ : Perm α} (hσ : σ ^ p = 1) :
    σ.fullCycleType = Multiset.replicate #{x | σ x = x} 1 +
      Multiset.replicate ((Fintype.card α - #{x | σ x = x}) / p) p := by
  have h := Multiset.eq_replicate_sum_div_of_forall_eq (pow_prime_eq_one_iff.mp hσ)
    fun h0 ↦ absurd (one_lt_of_mem_cycleType h0) (by simp)
  have hfix : #{x | σ x = x} = Fintype.card α - #σ.supportFinset := by
    rw [← count_one_fullCycleType_eq_card_filter, count_one_fullCycleType]
  rw [fullCycleType_def, parts_partition, add_comm, hfix, Nat.sub_sub_self (card_le_univ _),
    ← σ.sum_cycleType, ← h]

end Equiv.Perm
