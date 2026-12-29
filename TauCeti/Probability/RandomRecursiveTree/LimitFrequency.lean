/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.YuleSimon.Basic
import Mathlib.Analysis.PSeries

/-!
# The limiting out-degree distribution of random recursive trees

In a random recursive tree with affine attachment, a vertex other than the root with `k` children
has the attachment weight `w k = 1 - α + α k`. The proportion of vertices with `k` children tends
to the number `p k` with

`p 0 = 1 / (2 - α)`, `p (k + 1) = p k * w k / (1 + w (k + 1))`.

This file studies the sequence `p = TauCeti.RandomRecursiveTree.limitFrequency α` for `0 ≤ α ≤ 1`.
The recursion is equivalent to the balance equations `w k * p k = 1 - ∑ j ≤ k, p j`: vertices with
more than `k` children are created at the rate at which vertices with `k` children are chosen as
parents. The balance equations imply that no mass is lost at infinity, because `∑ 1 / w k = ∞`.

For uniform attachment, `α = 0`, the limit law is geometric with parameter `1 / 2`. For attachment
proportional to the degree, `α = 1 / 2`, it is the Yule–Simon law of shape `2` shifted by one, with
masses `4 / ((k + 1) (k + 2) (k + 3))`.

## Main results

* `TauCeti.RandomRecursiveTree.one_sub_sum_limitFrequency`: the balance equations.
* `TauCeti.RandomRecursiveTree.hasSum_limitFrequency`: the limiting frequencies add up to `1`.
* `TauCeti.RandomRecursiveTree.limitFrequency_zero_left`,
  `TauCeti.RandomRecursiveTree.limitFrequency_one_half`,
  `TauCeti.RandomRecursiveTree.limitFrequency_one_half_eq_yuleSimonMeasure`: the geometric and the
  Yule–Simon case.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), Proposition 10.3 and
  Theorem 13.6.
-/

public section

open Finset Filter TauCeti.Probability

namespace TauCeti.RandomRecursiveTree

variable {α : ℝ}

/-- The limiting proportion of vertices with `k` children in a random recursive tree with affine
attachment: `p 0 = 1 / (2 - α)` and `p (k + 1) = p k * (1 - α + α k) / (2 + α k)`. -/
noncomputable def limitFrequency (α : ℝ) : ℕ → ℝ
  | 0 => 1 / (2 - α)
  | k + 1 => limitFrequency α k * (1 - α + α * k) / (2 + α * k)

/-- The limiting proportion of leaves is `1 / (2 - α)`. -/
@[simp]
theorem limitFrequency_zero (α : ℝ) : limitFrequency α 0 = 1 / (2 - α) := (rfl)

/-- The recursion defining the limiting frequencies. -/
theorem limitFrequency_succ (α : ℝ) (k : ℕ) :
    limitFrequency α (k + 1) = limitFrequency α k * (1 - α + α * k) / (2 + α * k) := (rfl)

/-- For `0 ≤ α ≤ 1` the limiting frequencies are nonnegative. -/
theorem limitFrequency_nonneg (hα : 0 ≤ α) (hα₁ : α ≤ 1) (k : ℕ) : 0 ≤ limitFrequency α k := by
  induction k with
  | zero => rw [limitFrequency_zero]; exact one_div_nonneg.mpr (by linarith)
  | succ k ih =>
    have : 0 ≤ α * k := by positivity
    exact div_nonneg (mul_nonneg ih (by linarith)) (by linarith)

/-- For `0 ≤ α < 1` the limiting frequencies are positive. At `α = 1` only that
of the leaves is. -/
theorem limitFrequency_pos (hα : 0 ≤ α) (hα₁ : α < 1) (k : ℕ) : 0 < limitFrequency α k := by
  induction k with
  | zero => rw [limitFrequency_zero]; exact one_div_pos.mpr (by linarith)
  | succ k ih =>
    have : 0 ≤ α * k := by positivity
    exact div_pos (mul_pos ih (by linarith)) (by linarith)

/-- **The balance equations.** The total limiting frequency of the vertices with more than `k`
children is the attachment weight `1 - α + α k` times the limiting frequency of the vertices with
`k` children. -/
theorem one_sub_sum_limitFrequency (hα : 0 ≤ α) (hα₂ : α ≠ 2) (k : ℕ) :
    1 - ∑ j ∈ range (k + 1), limitFrequency α j = (1 - α + α * k) * limitFrequency α k := by
  induction k with
  | zero =>
    have : 2 - α ≠ 0 := sub_ne_zero.mpr hα₂.symm
    simp only [zero_add, range_one, sum_singleton, limitFrequency_zero, Nat.cast_zero, mul_zero,
      add_zero]
    field_simp
    ring
  | succ k ih =>
    have : (2 : ℝ) + α * k ≠ 0 := by positivity
    rw [sum_range_succ, ← sub_sub, ih, limitFrequency_succ]
    push_cast
    field_simp
    ring

/-- For `0 ≤ α ≤ 1` the limiting frequencies form a probability distribution on `ℕ`. -/
theorem hasSum_limitFrequency (hα : 0 ≤ α) (hα₁ : α ≤ 1) : HasSum (limitFrequency α) 1 := by
  have h0 := limitFrequency_nonneg hα hα₁
  have hbal := one_sub_sum_limitFrequency hα (hα₁.trans_lt one_lt_two).ne
  have hle (n : ℕ) : ∑ j ∈ range n, limitFrequency α j ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ) fun j _ _ ↦ h0 j).trans ?_
    have : 0 ≤ (1 - α + α * n) * limitFrequency α n :=
      mul_nonneg (add_nonneg (by linarith) (by positivity)) (h0 n)
    linarith [hbal n]
  have hs : Summable (limitFrequency α) := summable_of_sum_range_le h0 hle
  suffices 1 ≤ ∑' k, limitFrequency α k from
    le_antisymm (hs.tsum_le_of_sum_range_le hle) this ▸ hs.hasSum
  -- otherwise a mass `c > 0` is lost, and the balance equations give `p k ≥ c / (k + 1)`
  by_contra! hlt
  set c := 1 - ∑' k, limitFrequency α k with hc
  have hc0 : 0 < c := sub_pos.mpr hlt
  have hlow (k : ℕ) : ((k : ℝ) + 1)⁻¹ ≤ c⁻¹ * limitFrequency α k := by
    have h₁ : c ≤ (1 - α + α * k) * limitFrequency α k := by
      rw [← hbal k, hc]
      exact sub_le_sub_left (hs.sum_le_tsum _ fun j _ ↦ h0 j) 1
    have h₂ : (1 - α + α * k) * limitFrequency α k ≤ (k + 1) * limitFrequency α k :=
      mul_le_mul_of_nonneg_right (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) (h0 k)
    rw [inv_mul_eq_div, le_div_iff₀ hc0, inv_mul_le_iff₀ (by positivity)]
    exact h₁.trans h₂
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp ?_)
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ by simpa using hlow k)
    (hs.mul_left c⁻¹)

/-- **Uniform attachment.** At `α = 0` the limiting frequencies are the geometric masses
`2 ^ (-k - 1)`. -/
theorem limitFrequency_zero_left (k : ℕ) : limitFrequency 0 k = (1 / 2) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [limitFrequency_succ, ih, pow_succ _ (k + 1)]; ring

/-- **Degree attachment.** At `α = 1 / 2` the limiting proportion of vertices with `k` children is
`4 / ((k + 1) (k + 2) (k + 3))`: two thirds of the vertices are leaves, one sixth have one child. -/
theorem limitFrequency_one_half (k : ℕ) :
    limitFrequency (1 / 2) k = 4 / ((k + 1) * (k + 2) * (k + 3)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [limitFrequency_succ, ih]
    push_cast
    field_simp
    ring

/-- At `α = 1 / 2` the limiting law of the number of children plus one is the Yule–Simon law of
shape `2`. -/
theorem limitFrequency_one_half_eq_yuleSimonMeasure (k : ℕ) :
    limitFrequency (1 / 2) k = (yuleSimonMeasure 2).real {k + 1} := by
  rw [yuleSimonMeasure_real_singleton two_pos]
  induction k with
  | zero => rw [zero_add, yuleSimonWeightReal_one two_pos]; norm_num
  | succ k ih =>
    rw [limitFrequency_succ, ih, yuleSimonWeightReal_add_one k.succ_ne_zero]
    push_cast
    field_simp
    ring

end TauCeti.RandomRecursiveTree
