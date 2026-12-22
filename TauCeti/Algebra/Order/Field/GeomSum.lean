/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Geometric sum bounds in ordered fields

Geometric sums with a small nonnegative ratio admit a uniform first-order upper bound, also in
the reflected form `∑ j ≤ i, a ^ (i - j)`. A partial sum of `∑ A * q ^ j` with `0 ≤ A` and
`0 ≤ q < 1` is at most `A / (1 - q)`. Geometric sums with a ratio `x > 1` are at most
`x ^ n / (x - 1)`.
-/

public section

namespace TauCeti

/-- A geometric sum with ratio `0 ≤ a ≤ 1 / 2` is at most `1 + 2 * a`. -/
theorem geom_sum_le_one_add_two_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a : K} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, a ^ k ≤ 1 + 2 * a := by
  -- Mathlib bounds the sum by `1 / (1 - a)`, which is at most `1 + 2 * a` for `a ≤ 1 / 2`.
  have h : ∑ k ∈ Finset.range n, a ^ k ≤ 1 / (1 - a) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) ha (by linarith)
    rwa [pow_zero, ← Finset.range_eq_Ico] at h
  refine h.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  nlinarith

/-- The reflected geometric sum `∑ j ≤ i, a ^ (i - j)` with ratio `0 ≤ a ≤ 1 / 2` is at most
`1 + 2 * a`. -/
theorem sum_pow_sub_le_one_add_two_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a : K} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (i : ℕ) :
    ∑ j : Fin (i + 1), a ^ (i - (j : ℕ)) ≤ 1 + 2 * a := by
  have hr := Finset.sum_range_reflect (fun k => a ^ k) (i + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [Fin.sum_univ_eq_sum_range (fun k => a ^ (i - k)), hr]
  exact geom_sum_le_one_add_two_mul ha ha' _

/-- A partial sum of the geometric series `∑ A * q ^ j` with `0 ≤ A` and `0 ≤ q < 1` is at most
its full sum `A / (1 - q)`. -/
theorem sum_range_mul_pow_le_div_one_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A q : K} (hA : 0 ≤ A) (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, A * q ^ j ≤ A / (1 - q) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq₀ hq₁
  rw [← Finset.range_eq_Ico, pow_zero, one_div] at h
  rw [← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h hA

/-- A finite geometric sum with ratio `x > 1` is at most `x ^ n / (x - 1)`. -/
theorem geom_sum_le_pow_div_sub_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : K} (hx : 1 < x) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k ≤ x ^ n / (x - 1) := by
  rw [geom_sum_eq hx.ne' n]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end TauCeti
