/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The convolution recursion of the small Schröder numbers

Mathlib defines the small Schröder numbers `1, 1, 1, 3, 11, 45, …` as halves of the large ones.
This file proves the recursion that arises from splitting a combinatorial object in two parts:
`sₙ₊₂ + sₙ₊₁ = 2 ∑_{i + j = n} sᵢ₊₁ sⱼ₊₁`. Unlike `Nat.smallSchroder_succ` it holds for all `n`.
-/

public section

open Finset

namespace Nat

/-- The convolution recursion of the small Schröder numbers. -/
theorem smallSchroder_add_two_add_smallSchroder_add_one (n : ℕ) :
    smallSchroder (n + 2) + smallSchroder (n + 1) =
      2 * ∑ p ∈ antidiagonal n, smallSchroder (p.1 + 1) * smallSchroder (p.2 + 1) := by
  rcases n with _ | n
  · simp [smallSchroder_succ_eq_largeSchroder_div_two]
  have hL : ∀ i, largeSchroder i + (if i = 0 then 1 else 0) = 2 * smallSchroder (i + 1) := by
    rintro (_ | i)
    · simp
    · simp [two_mul_smallSchroder_succ]
  have hsum : ∑ p ∈ antidiagonal (n + 1), largeSchroder p.1 * largeSchroder p.2 +
      largeSchroder (n + 1) = largeSchroder (n + 2) := by
    rw [largeSchroder_succ (n + 1), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ largeSchroder i * largeSchroder j), Nat.range_succ_eq_Iic, add_comm]
  have hconv : 4 * ∑ p ∈ antidiagonal (n + 1), smallSchroder (p.1 + 1) * smallSchroder (p.2 + 1) =
      ∑ p ∈ antidiagonal (n + 1), largeSchroder p.1 * largeSchroder p.2 +
        2 * largeSchroder (n + 1) := by
    have h : ∀ i j, 4 * (smallSchroder (i + 1) * smallSchroder (j + 1)) =
        (largeSchroder i + if i = 0 then 1 else 0) * (largeSchroder j + if j = 0 then 1 else 0) :=
      fun i j ↦ by rw [hL, hL]; ring
    have hr : ∑ p ∈ antidiagonal (n + 1), largeSchroder p.1 * (if p.2 = 0 then 1 else 0) =
        largeSchroder (n + 1) := by
      simp [Finset.Nat.sum_antidiagonal_succ']
    have hl : ∑ p ∈ antidiagonal (n + 1), (if p.1 = 0 then 1 else 0) * largeSchroder p.2 =
        largeSchroder (n + 1) := by
      simp [Finset.Nat.sum_antidiagonal_succ]
    have hlr : ∑ p ∈ antidiagonal (n + 1),
        (if p.1 = 0 then 1 else 0) * (if p.2 = 0 then 1 else 0) = 0 := by
      simp [Finset.Nat.sum_antidiagonal_succ]
    simp only [mul_sum, h, add_mul, mul_add, sum_add_distrib, hr, hl, hlr]
    ring
  have h₁ := two_mul_smallSchroder_succ (n := n + 1) (by omega)
  have h₂ : 2 * smallSchroder (n + 1 + 2) = largeSchroder (n + 2) :=
    two_mul_smallSchroder_succ (n := n + 2) (by omega)
  omega

end Nat
