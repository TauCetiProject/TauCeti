/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Real power primitives normalized at height one

The primitive of a real power on positive heights is logarithmic at exponent `-1`.
All other exponents use the power rule, with the integration constant fixed at height one.
-/

public section

namespace TauCeti
open MeasureTheory Set

/-! ### Normalized primitives on positive intervals -/

section

open scoped Interval

/-- The primitive of `y ^ a` normalized to vanish at height one. The exceptional exponent
`a = -1` is kept as a logarithm rather than discarded by division by zero. -/
noncomputable def resonantPowerPrimitive (a y : ℝ) : ℝ :=
  if a = -1 then Real.log y else (y ^ (a + 1) - 1) / (a + 1)

/-- The normalized primitive at exponent `-1` is the real logarithm. -/
@[simp]
theorem resonantPowerPrimitive_neg_one (y : ℝ) : resonantPowerPrimitive (-1) y = Real.log y := by
  simp [resonantPowerPrimitive]

/-- Away from exponent `-1`, the normalized primitive is given by the power rule. -/
theorem resonantPowerPrimitive_of_ne {a : ℝ} (ha : a ≠ -1) (y : ℝ) :
    resonantPowerPrimitive a y = (y ^ (a + 1) - 1) / (a + 1) := by
  simp [resonantPowerPrimitive, ha]

/-- The primitive vanishes at height one. -/
@[simp] theorem resonantPowerPrimitive_one (a : ℝ) : resonantPowerPrimitive a 1 = 0 := by
  simp [resonantPowerPrimitive]

/-- The primitive differentiates to the real power at nonzero heights. -/
theorem hasDerivAt_resonantPowerPrimitive (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (resonantPowerPrimitive a) (y ^ a) y := by
  by_cases ha : a = -1
  · subst a
    convert Real.hasDerivAt_log hy using 1
    · funext t
      simp only [resonantPowerPrimitive_neg_one]
    · exact Real.rpow_neg_one y
  · have hp := (Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl hy)).sub_const 1
    have h := hp.div_const (a + 1)
    have ha' : a + 1 ≠ 0 := by
      intro hzero
      apply ha
      linarith
    convert h using 1
    · funext t
      exact resonantPowerPrimitive_of_ne ha t
    · rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha']

/-- The normalized primitive formula, including the logarithmic resonance at exponent `-1`. -/
theorem integral_rpow_eq_resonantPowerPrimitive (a : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ t in (1 : ℝ)..y, t ^ a) = resonantPowerPrimitive a y := by
  by_cases ha : a = -1
  · subst a
    simp [Real.rpow_neg_one, integral_inv_of_pos zero_lt_one hy]
  · rw [integral_rpow (Or.inr ⟨ha, notMem_uIcc_of_lt zero_lt_one hy⟩),
      resonantPowerPrimitive_of_ne ha, Real.one_rpow]

/-- Integrating a real power cast to `ℂ` against a constant multiplies its primitive by that
constant. -/
theorem integral_ofReal_rpow_mul_eq_resonantPowerPrimitive_mul (a : ℝ) (c : ℂ)
    {y : ℝ} (hy : 0 < y) :
    (∫ t in (1 : ℝ)..y, ((t ^ a : ℝ) : ℂ) * c) =
      ((resonantPowerPrimitive a y : ℝ) : ℂ) * c := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_rpow_eq_resonantPowerPrimitive a hy]

end

end TauCeti
