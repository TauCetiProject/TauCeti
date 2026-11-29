/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Field.Basic

/-!
# Quadratic and trigonometric inequalities in `ℝ≥0∞`

This file provides extended-real inequalities obtained by passing to `ℝ` on finite quantities.

## Main declarations

* `ENNReal.sq_add_four_mul_sq_le_of_forall_ofReal_mul_add_le`: converts the scaled family
  `ENNReal.ofReal (1 - τ) * a + 2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * b ≤ c` (`0 ≤ τ ≤ 1`) for
  finite `a, b, c` into the Pythagorean inequality `a ^ 2 + 4 * b ^ 2 ≤ c ^ 2`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- Convert a scaled `ℝ≥0∞` excess family `(1 - τ) a + 2 √(2 τ - τ²) b ≤ c` for finite `a, b, c`
into the Pythagorean inequality `a² + 4 b² ≤ c²`. -/
theorem sq_add_four_mul_sq_le_of_forall_ofReal_mul_add_le {a b c : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
      ENNReal.ofReal (1 - τ) * a + 2 * ENNReal.ofReal √(2 * τ - τ ^ 2) * b ≤ c) :
    a ^ 2 + 4 * b ^ 2 ≤ c ^ 2 := by
  have hreal : a.toReal ^ 2 + 4 * b.toReal ^ 2 ≤ c.toReal ^ 2 := by
    have hsq : a.toReal ^ 2 + (2 * b.toReal) ^ 2 ≤ c.toReal ^ 2 := by
      refine (TauCeti.sq_add_sq_le_sq_iff_forall_mul_add_mul_le ENNReal.toReal_nonneg
        (by positivity) ENNReal.toReal_nonneg).2 fun c' s' hc0 hs'0 hcs ↦ ?_
      have hc1 : c' ≤ 1 := by nlinarith [sq_nonneg s']
      have hlt := ENNReal.toReal_mono hc (h (sub_nonneg.2 hc1) (by linarith))
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hb),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hlt
      have h1 : 1 - (1 - c') = c' := by ring
      have h2 : 2 * (1 - c') - (1 - c') ^ 2 = s' ^ 2 := by linarith
      rw [h1, h2, Real.sqrt_sq hs'0, ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal hs'0] at hlt
      linarith
    linarith
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb, ENNReal.ofReal_toReal hc] at hof
  exact hof

end ENNReal
