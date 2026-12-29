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
import Mathlib.Tactic.Abel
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
  let F (n j : ℕ) : M := (n.choose (2 * j) * (2 * j - 1)‼ * r ^ j) • φ^[n - 2 * j] (G 0)
  have hF {n j : ℕ} (h : n < 2 * j) : F n j = 0 := by simp [F, Nat.choose_eq_zero_of_lt h]
  have hF₀ (n : ℕ) : F (n + 1) 0 = φ (F n 0) := by simp [F, Function.iterate_succ_apply']
  -- the recurrence for the numbers of involutions, applied to each term
  have hF_succ (n j : ℕ) :
      F (n + 2) (j + 1) = φ (F (n + 1) (j + 1)) + (r * (n + 1)) • F n j := by
    have hφ : φ (F (n + 1) (j + 1)) =
        ((n + 1).choose (2 * (j + 1)) * (2 * (j + 1) - 1)‼ * r ^ (j + 1)) •
          φ^[n - 2 * j] (G 0) := by
      obtain hj | hj := lt_or_ge (n + 1) (2 * (j + 1))
      · simp [hF hj, Nat.choose_eq_zero_of_lt hj]
      · rw [map_nsmul, ← Function.iterate_succ_apply' φ,
          show (n + 1 - 2 * (j + 1)).succ = n - 2 * j by omega]
    rw [hφ, smul_smul, ← add_smul]
    simp only [F, Nat.choose_mul_doubleFactorial_succ,
      show n + 2 - 2 * (j + 1) = n - 2 * j by omega]
    congr 1
    ring
  -- the terms with `2 * j > n` vanish, so the range of summation may be enlarged
  have key (n N : ℕ) (hN : n < N) : G n = ∑ j ∈ range N, F n j := by
    induction n using Nat.twoStepInduction generalizing N with
    | zero =>
      rw [sum_eq_single_of_mem 0 (mem_range.2 hN) fun j _ hj ↦ hF (by omega)]
      simp [F]
    | one =>
      rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun j _ hj ↦ hF (by omega)]
      simp [F, h₁]
    | more n ih₀ ih₁ =>
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hN)
      calc G (n + 2) = φ (G (n + 1)) + (r * (n + 1)) • G n := h₂ n
        _ = φ (∑ j ∈ range (N + 1), F (n + 1) j) + (r * (n + 1)) • ∑ j ∈ range N, F n j := by
          rw [← ih₁ (N + 1) (by omega), ← ih₀ N (by omega)]
        _ = ∑ j ∈ range N, (φ (F (n + 1) (j + 1)) + (r * (n + 1)) • F n j) +
              φ (F (n + 1) 0) := by
          rw [sum_range_succ', map_add, map_sum, smul_sum, sum_add_distrib]
          abel
        _ = ∑ j ∈ range (N + 1), F (n + 2) j := by
          simp only [sum_range_succ', hF_succ, hF₀ (n + 1)]
  rw [key n (n + 1) n.lt_succ_self]
  refine (sum_subset (range_mono (by omega)) fun j _ hj ↦ hF ?_).symm
  rw [mem_range, not_lt] at hj
  omega

end TauCeti
