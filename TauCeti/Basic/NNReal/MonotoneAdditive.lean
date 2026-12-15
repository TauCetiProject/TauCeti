/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Monotone additive functions on `ℝ≥0`

A monotone function `f : ℝ≥0 → ℝ` with `f (s + t) = f s + f t` is linear, `f t = t * f 1`. This is
the monotone case of Cauchy's functional equation. It identifies a quantity of a process with
stationary independent increments that adds up along time and grows with time, such as the
variance of a Lévy process at time `t`, as `t` times its value at time `1`.
-/

public section

open scoped NNReal

/-- A monotone additive function `f : ℝ≥0 → ℝ` is linear: `f t = t * f 1`. -/
theorem Monotone.apply_eq_mul_of_map_add {f : ℝ≥0 → ℝ} (hf : Monotone f)
    (hadd : ∀ s t, f (s + t) = f s + f t) (t : ℝ≥0) : f t = t * f 1 := by
  have hf0 : f 0 = 0 := by simpa using hadd 0 0
  have h1 : 0 ≤ f 1 := by simpa [hf0] using hf zero_le_one
  -- As an additive map, `f` commutes with multiplication by nonnegative rationals.
  let F : ℝ≥0 →+ ℝ := ⟨⟨f, hf0⟩, hadd⟩
  have hfrac (k n : ℕ) : f (k / n) = k / n * f 1 := by
    simpa [F] using map_nnratCast_smul F ℝ≥0 ℝ (k / n) 1
  -- With `k = ⌊n t⌋₊`, `t` lies between `k / n` and `(k + 1) / n`, so `|f t - t f 1| ≤ f 1 / n`.
  have hle (n : ℕ) (hn : n ≠ 0) : |f t - t * f 1| ≤ f 1 / n := by
    have hn' : (0 : ℝ≥0) < n := by positivity
    set k := ⌊(n : ℝ≥0) * t⌋₊
    have hk : (k : ℝ≥0) / n ≤ t := by
      rw [div_le_iff₀' hn']
      exact Nat.floor_le (by positivity)
    have hk' : t ≤ (k + 1 : ℕ) / n := by
      rw [le_div_iff₀' hn']
      exact_mod_cast (Nat.lt_floor_add_one _).le
    have hlo := hf hk
    have hhi := hf hk'
    rw [hfrac k n] at hlo
    rw [hfrac (k + 1) n] at hhi
    have hk₁ : (k : ℝ) / n ≤ t := by exact_mod_cast hk
    have hk₂ : (t : ℝ) ≤ (k + 1 : ℕ) / n := by exact_mod_cast hk'
    push_cast at hhi hk₂
    have hsplit : ((k : ℝ) + 1) / n * f 1 = k / n * f 1 + f 1 / n := by ring
    rw [abs_sub_le_iff]
    constructor <;>
      linarith [mul_le_mul_of_nonneg_right hk₁ h1, mul_le_mul_of_nonneg_right hk₂ h1]
  refine eq_of_abs_sub_nonpos (le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (f 1)) ?_)
  filter_upwards [Filter.eventually_ne_atTop 0] with n hn using hle n hn
