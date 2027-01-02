/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import TauCeti.Algebra.Order.Field.InvOneAdd.Basic
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Data.ENNReal.Inv

/-!
# The distance `|(1 + x)⁻¹ - (1 + y)⁻¹|` on `[0, ∞]`

The map `x ↦ (1 + x)⁻¹` is a decreasing bijection from `[0, ∞]` to `[0, 1]`, so
`|(1 + x)⁻¹ - (1 + y)⁻¹|` is a bounded distance on `[0, ∞]`. This file gives the basic facts on its
square, written `‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2`.

## Main results

* `ENNReal.sq_eNorm_toReal_inv_one_add_sub`: for finite `x` and `y`, it is the corresponding real
  square for `x.toReal` and `y.toReal`.
* `ENNReal.sq_eNorm_toReal_inv_one_add_sub_eq_zero`: it vanishes exactly when `x = y`.
* `ENNReal.two_add_sq_eNorm_toReal_inv_one_add_sub_le`: for `x` positive and finite and any `y`,
  `2` plus this square is at most `y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b))`, for all
  weights `a` and `b`.
-/

public section

open scoped ENNReal NNReal

/-- For finite `x` and `y` in `ℝ≥0∞`, the square of the distance between `1 / (1 + x)` and
`1 / (1 + y)` is the corresponding real square for `x.toReal` and `y.toReal`. -/
theorem ENNReal.sq_eNorm_toReal_inv_one_add_sub {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2
      = .ofReal (((1 + x.toReal)⁻¹ - (1 + y.toReal)⁻¹) ^ 2) := by
  rw [ENNReal.toReal_inv_one_add hx, ENNReal.toReal_inv_one_add hy, Real.enorm_sq_eq_ofReal_sq]

/-- The square of the distance between `1 / (1 + x)` and `1 / (1 + y)` vanishes only for `x = y`,
for all `x` and `y` in `ℝ≥0∞`. -/
@[simp↓]
theorem ENNReal.sq_eNorm_toReal_inv_one_add_sub_eq_zero {x y : ℝ≥0∞} :
    ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2 = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [sq_eq_zero_iff, eNorm_eq_zero, sub_eq_zero,
    ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), inv_inj] at h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h

/-- For `x` positive and finite and any `y` in `ℝ≥0∞`, a lower bound on the sum of the two ratios
of `x` and `y` with weights `a` and `b`: up to an error controlled by the deficits `1 - a` and
`1 - b`, which are `0` for weights larger than `1`, it exceeds `2` by at least the square of the
distance between `1 / (1 + x)` and `1 / (1 + y)`. -/
theorem ENNReal.two_add_sq_eNorm_toReal_inv_one_add_sub_le {x y : ℝ≥0∞} (hx0 : x ≠ 0)
    (hx : x ≠ ∞) (a b : ℝ≥0∞) :
    2 + ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2
      ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b)) := by
  -- at `y = 0` and `y = ∞`, one ratio is infinite unless its weight vanishes, and then the
  -- correction for this weight is `3`
  have h_three : 2 + ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2 ≤ 3 := by
    have h_mem (z : ℝ≥0∞) : (1 + z)⁻¹.toReal ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)⟩
    rw [← two_add_one_eq_three]
    gcongr
    refine pow_le_one₀ zero_le ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
    exact abs_sub_le_of_nonneg_of_le (h_mem x).1 (h_mem x).2 (h_mem y).1 (h_mem y).2
  obtain rfl | hy0 := eq_or_ne y 0
  · obtain rfl | hb0 := eq_or_ne b 0
    · exact h_three.trans (le_add_left (le_add_left (by simp)))
    · simp [ENNReal.div_zero hx0, ENNReal.top_mul hb0]
  obtain rfl | hy := eq_or_ne y ∞
  · obtain rfl | ha0 := eq_or_ne a 0
    · exact h_three.trans (le_add_left (le_add_right (by simp)))
    · simp [ENNReal.top_div_of_ne_top hx, ENNReal.top_mul ha0]
  -- it suffices to prove the bound for the weights `min 1 a` and `min 1 b`
  wlog h : a ≤ 1 ∧ b ≤ 1 generalizing a b
  · have h_sub (c : ℝ≥0∞) : 1 - min 1 c = 1 - c := by
      obtain hc | hc := le_total 1 c <;> simp [hc, tsub_eq_zero_of_le]
    refine (this (min 1 a) (min 1 b) ⟨min_le_left _ _, min_le_left _ _⟩).trans ?_
    rw [h_sub, h_sub]
    gcongr <;> exact min_le_right _ _
  obtain ⟨ha, hb⟩ := h
  rw [ENNReal.sq_eNorm_toReal_inv_one_add_sub hx hy]
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top ha
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hx_pos := ENNReal.toReal_pos hx0 hx
  have hy_pos := ENNReal.toReal_pos hy0 hy
  have h := ENNReal.ofReal_le_ofReal <|
    TauCeti.two_add_sq_inv_one_add_sub_inv_one_add_le hx_pos hy_pos
      a.coe_nonneg ha' b.coe_nonneg hb'
  have : 0 ≤ 1 - (a : ℝ) := sub_nonneg.2 ha'
  have : 0 ≤ 1 - (b : ℝ) := sub_nonneg.2 hb'
  simpa (disch := first | positivity | assumption) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_sub, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal] using h
