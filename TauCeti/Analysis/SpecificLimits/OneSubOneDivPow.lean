/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Exponential

/-!
# The sequence `(1 - 1/n)ⁿ`

The sequence `(1 - 1/n)ⁿ` increases in `n ≥ 1` (`TauCeti.monotoneOn_one_sub_one_div_pow`), is at
most `e⁻¹` (`TauCeti.one_sub_one_div_pow_le_exp_neg_one`) and tends to `e⁻¹`
(`TauCeti.tendsto_one_sub_one_div_pow`). The monotonicity step `(1 - 1/n)ⁿ ≤ (1 - 1/(n+1))ⁿ⁺¹`
follows from Bernoulli's inequality applied to the ratio `n² / (n² - 1)`.
-/

public section

open Filter Topology

namespace TauCeti

/-- For `n ≥ 1`, `(1 - 1/n)ⁿ ≤ (1 - 1/(n + 1))ⁿ⁺¹`. -/
theorem one_sub_one_div_pow_le_succ {n : ℕ} (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  rcases hn.eq_or_lt with rfl | hn2
  · norm_num
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hx : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  set x := 1 - 1 / (n : ℝ)
  set y := 1 - 1 / ((n + 1 : ℕ) : ℝ)
  have hn1 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hyx : y = x * (1 + 1 / ((n : ℝ) ^ 2 - 1)) := by
    simp only [x, y, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hB := one_add_mul_le_pow (a := 1 / ((n : ℝ) ^ 2 - 1))
    ((by norm_num : (-2 : ℝ) ≤ 0).trans (by positivity)) n
  have hy0 : 0 ≤ y := by
    simp only [y]
    rw [sub_nonneg, div_le_one (by positivity)]
    simp
  have hy : 1 ≤ y * (1 + n * (1 / ((n : ℝ) ^ 2 - 1))) := by
    simp only [y, Nat.cast_add, Nat.cast_one]
    rw [one_sub_div (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
    field_simp
    nlinarith
  calc x ^ n ≤ x ^ n * (y * (1 + n * (1 / ((n : ℝ) ^ 2 - 1)))) :=
        le_mul_of_one_le_right (by positivity) hy
    _ ≤ x ^ n * (y * (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n) := by
        gcongr
    _ = y ^ (n + 1) := by rw [pow_succ, hyx, mul_pow]; ring

/-- The sequence `(1 - 1/n)ⁿ` increases in `n ≥ 1`. -/
theorem monotoneOn_one_sub_one_div_pow :
    MonotoneOn (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n) (Set.Ici 1) :=
  monotoneOn_nat_Ici_of_le_succ fun _ hn ↦ one_sub_one_div_pow_le_succ hn

/-- The sequence `(1 - 1/n)ⁿ` tends to `e⁻¹`. -/
theorem tendsto_one_sub_one_div_pow :
    Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-1))) :=
  (Real.tendsto_one_add_div_pow_exp (-1)).congr fun _ ↦ by rw [neg_div, ← sub_eq_add_neg]

/-- For `n ≥ 1`, `(1 - 1/n)ⁿ ≤ e⁻¹`. -/
theorem one_sub_one_div_pow_le_exp_neg_one {n : ℕ} (hn : n ≠ 0) :
    (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn']
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hle : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / n)) := by
    linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
  calc (1 - 1 / (n : ℝ)) ^ n ≤ Real.exp (-(1 / n)) ^ n := by gcongr
    _ = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; field_simp

end TauCeti
