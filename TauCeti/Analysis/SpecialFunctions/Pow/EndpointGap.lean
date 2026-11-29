/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Endpoint differences of complex powers

Above `1`, normalized differences of complex powers with real part of the exponent at most
`1` are bounded by the endpoint gap. The estimate stays uniform as the exponent tends to zero.
-/

public section

namespace Complex

/-- The normalized difference of two powers with real bases `1 ≤ a ≤ b` and exponent of real
part at most `1` has norm at most `b - a`. -/
theorem norm_cpow_sub_div_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {ρ : ℂ} (hρ : ρ.re ≤ 1) : ‖((b : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ b - a := by
  by_cases hzero : ρ = 0
  · simp [hzero, sub_nonneg.mpr hab]
  have hsub : ρ - 1 ≠ -1 := by
    intro h
    apply hzero
    linear_combination h
  have hmem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    simp only [Set.mem_Icc, not_and]
    exact fun h ↦ (not_le.mpr (zero_lt_one.trans_le ha) h).elim
  have heq := integral_cpow (a := a) (b := b) (.inr ⟨hsub, hmem⟩)
  rw [sub_add_cancel] at heq
  rw [← heq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t ht ↦ ?_).trans_eq ?_
  · rw [Set.uIoc_of_le hab] at ht
    have ht₁ := ha.trans ht.1.le
    rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le ht₁), sub_re, one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht₁ (sub_nonpos.mpr hρ)
  · simp [abs_of_nonneg (sub_nonneg.mpr hab)]

end Complex
