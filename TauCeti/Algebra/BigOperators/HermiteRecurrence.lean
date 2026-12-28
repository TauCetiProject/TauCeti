/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# The Hermite recurrence in a commutative monoid

Let `φ` be an additive endomorphism of a commutative monoid and let `G` be a sequence with
`G 1 = φ (G 0)` and `G (n + 2) = φ (G (n + 1)) + r (n + 1) G n`. This file solves the recurrence:
`G n = ∑_{j ≤ n / 2} C(n, 2j) (2j - 1)‼ rʲ φⁿ⁻²ʲ (G 0)`.

Up to signs, this is the three-term recurrence of the probabilists' Hermite polynomials, with `φ`
in place of multiplication by the variable, and `C(n, 2j) (2j - 1)‼` is the number of involutions
of `n` letters with `j` transpositions.

## Main results

* `TauCeti.eq_sum_choose_mul_doubleFactorial_smul_iterate`: the solution of the recurrence.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

variable {M : Type*} [AddCommMonoid M]

/-- **The Hermite recurrence.** If `G 1 = φ (G 0)` and `G (n + 2) = φ (G (n + 1)) + r (n + 1) G n`
for an additive endomorphism `φ`, then
`G n = ∑_{j ≤ n / 2} C(n, 2j) (2j - 1)‼ rʲ φⁿ⁻²ʲ (G 0)`. -/
theorem eq_sum_choose_mul_doubleFactorial_smul_iterate (φ : M →+ M) (r : ℕ) (G : ℕ → M)
    (h₁ : G 1 = φ (G 0)) (h₂ : ∀ n, G (n + 2) = φ (G (n + 1)) + (r * (n + 1)) • G n) (n : ℕ) :
    G n = ∑ j ∈ range (n / 2 + 1),
      (n.choose (2 * j) * (2 * j - 1)‼ * r ^ j) • φ^[n - 2 * j] (G 0) := by
  -- the terms with `2 * j > n` vanish, so the range of summation may be enlarged
  have key (n N : ℕ) (hN : n < N) : G n = ∑ j ∈ range N,
      (n.choose (2 * j) * (2 * j - 1)‼ * r ^ j) • φ^[n - 2 * j] (G 0) := by
    induction n using Nat.twoStepInduction generalizing N with
    | zero =>
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
      simp [sum_range_succ', Nat.choose_eq_zero_of_lt]
    | one =>
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
      rw [sum_range_succ', sum_eq_zero fun j _ ↦ by
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul, zero_smul]]
      simp [h₁]
    | more n ih₀ ih₁ =>
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hN)
      rw [h₂, ih₀ (0 + N) (by omega), ih₁ (0 + N + 1) (by omega), map_sum, smul_sum,
        sum_range_succ', sum_range_succ', add_right_comm, ← sum_add_distrib]
      refine congrArg₂ _ (sum_congr rfl fun j _ ↦ ?_) (by simp [← Function.iterate_succ_apply'])
      rw [Nat.choose_mul_doubleFactorial_succ, map_nsmul, ← Function.iterate_succ_apply' φ,
        add_mul, add_smul, smul_smul, show n + 2 - 2 * (j + 1) = n - 2 * j by omega]
      refine congrArg₂ _ ?_ (by congr 1; ring)
      obtain hj | hj := le_or_gt (2 * (j + 1)) (n + 1)
      · rw [show (n + 1 - 2 * (j + 1)).succ = n - 2 * j by omega]
      · simp [Nat.choose_eq_zero_of_lt hj]
  rw [key n (n + 1) n.lt_succ_self]
  refine (sum_subset (range_mono (by omega)) fun j _ hj ↦ ?_).symm
  rw [mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul, zero_smul]

end TauCeti
