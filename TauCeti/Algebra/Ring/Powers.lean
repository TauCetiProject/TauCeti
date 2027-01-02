/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.Ring.OfSemiring

/-!
# Coincidence sets of distinct natural powers in a commutative semiring

In a commutative semiring `K` with cancellation away from zero (`IsCancelMulZero K`), the
coincidence set `{x : K | x ^ m = x ^ n}` is finite for all `m ≠ n`
(`TauCeti.finite_setOf_pow_eq_pow`).
-/

public section

open Polynomial

namespace TauCeti

-- When `1` has an additive inverse in `K`, the semiring `K` is a commutative ring, and the set is
-- contained in the root set of the nonzero polynomial `X ^ m - X ^ n`.
private theorem finite_setOf_pow_eq_pow_of_exists_add_one_eq_zero {K : Type*}
    [CommSemiring K] [IsCancelMulZero K] {m n : ℕ} (hmn : m ≠ n) (hneg : ∃ a : K, a + 1 = 0) :
    {x : K | x ^ m = x ^ n}.Finite := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Set.subsingleton_of_subsingleton.finite
  · obtain ⟨a, ha⟩ := hneg
    let : CommRing K := CommSemiring.toCommRingOfAddOneEqZero ha
    have : IsDomain K := {}
    have hP : (X ^ m - X ^ n : K[X]) ≠ 0 := fun h ↦ by
      simpa [hmn] using congrArg (fun p : K[X] ↦ p.coeff m) h
    refine (finite_setOfPred_isRoot hP).subset fun x hx ↦ ?_
    simpa [sub_eq_zero] using hx

-- When `1` has no additive inverse in `K` and `m < n = m + k + 1`, every `y ∉ {0, 1}` with
-- `y ^ m = y ^ n` satisfies `y ^ (k + 1) = 1`, which gives an additive inverse of `1`.
private theorem finite_setOf_pow_eq_pow_of_lt_of_not_exists_add_one_eq_zero {K : Type*}
    [CommSemiring K] [IsCancelMulZero K] {m n : ℕ} (hlt : m < n) (hneg : ¬ ∃ a : K, a + 1 = 0) :
    {x : K | x ^ m = x ^ n}.Finite := by
  refine (Set.toFinite ({0, 1} : Set K)).subset fun y hy => ?_
  by_contra hy01
  have ⟨hy0, hy1⟩ : y ≠ 0 ∧ y ≠ 1 := by simpa [Set.mem_insert_iff, not_or] using hy01
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hpow : y ^ (k + 1) = 1 :=
    (mul_left_cancel₀ (pow_ne_zero m hy0) (by rw [mul_one, ← pow_add, ← add_assoc]; exact hy)).symm
  exact hneg (exists_add_one_eq_zero_of_pow_eq_one hy1 k.succ_ne_zero hpow)

/-- In a commutative semiring with cancellation away from zero, the set of elements satisfying
`x ^ m = x ^ n` is finite whenever `m ≠ n`. -/
theorem finite_setOf_pow_eq_pow {K : Type*} [CommSemiring K] [IsCancelMulZero K]
    {m n : ℕ} (hmn : m ≠ n) : {x : K | x ^ m = x ^ n}.Finite := by
  by_cases hneg : ∃ a : K, a + 1 = 0
  · exact finite_setOf_pow_eq_pow_of_exists_add_one_eq_zero hmn hneg
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact finite_setOf_pow_eq_pow_of_lt_of_not_exists_add_one_eq_zero hlt hneg
    · simpa only [eq_comm] using
        finite_setOf_pow_eq_pow_of_lt_of_not_exists_add_one_eq_zero hgt hneg

end TauCeti
