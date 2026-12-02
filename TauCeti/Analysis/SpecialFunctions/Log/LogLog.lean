/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The iterated logarithm and the scale `√(k * log (log k))`

This file records elementary facts about the iterated logarithm `log ∘ log` and the scale
`√(k * log (log k))` of the law of the iterated logarithm:

* `TauCeti.log_log_add_one_sub_log_log_le`: for `x > 1`, the increment of `log ∘ log` over
  `[x, x + 1]` is at most `1 / (x * log x)`, the discrete form of
  `d/dx log (log x) = 1 / (x log x)`;
* `TauCeti.monotone_sqrt_mul_log_log`: the scale `k ↦ √(k * log (log k))` is monotone on `ℕ`;
* `TauCeti.tendsto_sqrt_mul_log_log`: the scale `k ↦ √(k * log (log k))` tends to infinity.
-/

public section

open Filter Real

namespace TauCeti

/-- The increment of `log ∘ log` over `[x, x + 1]` is at most `1 / (x * log x)`. -/
theorem log_log_add_one_sub_log_log_le {x : ℝ} (hx : 1 < x) :
    log (log (x + 1)) - log (log x) ≤ 1 / (x * log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos hx
  have hl1 : 0 < log (x + 1) := log_pos (by linarith)
  have h1 : log (x + 1) - log x ≤ 1 / x := by
    rw [← log_div (by linarith) hx0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [← log_div hl1.ne' hl.ne']
  refine (log_le_sub_one_of_pos (div_pos hl1 hl)).trans ?_
  rw [div_sub_one hl.ne', ← div_div]
  exact div_le_div_of_nonneg_right h1 hl.le

/-- The scale `√(k * log (log k))` is monotone on `ℕ`: it is `0` for `k ≤ 2`, where
`k * log (log k) ≤ 0`, and increasing from there on. -/
theorem monotone_sqrt_mul_log_log : Monotone fun k : ℕ ↦ √(k * log (log k)) := by
  intro m n hmn
  dsimp only
  rcases le_or_gt ((m : ℝ) * log (log m)) 0 with h | h
  · rw [sqrt_eq_zero'.mpr h]
    exact sqrt_nonneg _
  have hm : (m : ℝ) ≠ 0 := by
    rintro hm
    rw [hm, zero_mul] at h
    exact lt_irrefl _ h
  have hLm : 0 < log (log (m : ℝ)) := pos_of_mul_pos_right h (Nat.cast_nonneg m)
  have hlm : 0 < log (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mp hm))
    refine lt_of_le_of_ne (log_nonneg hm1) fun h0 ↦ ?_
    rw [← h0, log_zero] at hLm
    exact lt_irrefl _ hLm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  refine sqrt_le_sqrt (mul_le_mul hmn' ?_ hLm.le (Nat.cast_nonneg n))
  exact log_le_log hlm (log_le_log (lt_of_le_of_ne (Nat.cast_nonneg m) (Ne.symm hm)) hmn')

/-- The scale `√(k * log (log k))` tends to infinity. -/
theorem tendsto_sqrt_mul_log_log :
    Tendsto (fun k : ℕ ↦ √(k * log (log k))) atTop atTop := by
  have hlog : Tendsto (fun k : ℕ ↦ log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_log_atTop.comp hlog))

end TauCeti
