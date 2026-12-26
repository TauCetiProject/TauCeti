/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The convolution recursion of the small Schröder numbers

Mathlib defines the small Schröder numbers by `s₀ = s₁ = 1` and `sₙ₊₁ = Lₙ / 2` for `n ≥ 1`, where
`Lₙ` are the large Schröder numbers, so they begin `1, 1, 1, 3, 11, 45, …`. This file proves the
recursion that arises from splitting a combinatorial object in two parts:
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
  -- Mathlib's recursion has the interior terms of the sum; the two end terms are `sₙ₊₂` each.
  have hIoo : ∑ i ∈ Ioo 0 (n + 1), smallSchroder (i + 1) * smallSchroder (n + 2 - i) =
      ∑ i ∈ range n, smallSchroder (i + 1 + 1) * smallSchroder (n + 1 - (i + 1) + 1) := by
    rw [← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun i hi ↦ ?_
    rw [mem_range] at hi
    congr 2 <;> omega
  have h : smallSchroder (n + 1 + 2) = 3 * smallSchroder (n + 1 + 1) +
      2 * ∑ i ∈ range n, smallSchroder (i + 1 + 1) * smallSchroder (n + 1 - (i + 1) + 1) := by
    rw [← hIoo]
    exact smallSchroder_succ (n := n + 2) (by omega)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ smallSchroder (i + 1) * smallSchroder (j + 1)), sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, zero_add, smallSchroder_one, one_mul, mul_one]
  omega

end Nat
