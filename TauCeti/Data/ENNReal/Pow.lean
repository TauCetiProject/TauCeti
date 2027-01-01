/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# Powers in the extended nonnegative reals

A finite constant in a uniform comparison of powers does not affect the order
of the bases (`ENNReal.le_of_forall_pow_le_mul_pow`). This applies to the iterates of two volume
factors.

A finite multiple of a positive power of `δ` is as small as desired for some `δ ≠ 0`
(`ENNReal.exists_ne_zero_mul_pow_le`).
-/

public section

open scoped ENNReal

/-- If every power of `a` is at most a fixed finite multiple of the same power
of `b`, then `a ≤ b`. -/
theorem ENNReal.le_of_forall_pow_le_mul_pow {a b c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ∀ n : ℕ, a ^ n ≤ c * b ^ n) :
    a ≤ b := by
  by_cases hb : b = ∞
  · simp [hb]
  have ha : a ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hc hb) (by simpa using h 1)
  by_cases hb0 : b = 0
  · simpa [hb0] using h 1
  rw [← ENNReal.toReal_le_toReal ha hb]
  have hp := ENNReal.toReal_pos hb0 hb
  refine TauCeti.le_of_forall_pow_two_pow_le (m := c.toReal) hp fun j ↦ ?_
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (ENNReal.pow_ne_top hb)) (h (2 ^ j))
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow] at hl
  exact hl

/-- For a finite constant `c` and a positive exponent `n`, every `ε ≠ 0` in `[0, ∞]` is at least
`c * δ ^ n` for some `δ ≠ 0`. -/
theorem ENNReal.exists_ne_zero_mul_pow_le {c ε : ℝ≥0∞} {n : ℕ} (hc : c ≠ ∞) (hn : n ≠ 0)
    (hε : ε ≠ 0) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ c * δ ^ n ≤ ε := by
  refine ⟨min (ε / c) 1, by simp [hε, hc], ?_⟩
  calc c * min (ε / c) 1 ^ n ≤ c * (ε / c) := by
        gcongr
        exact (pow_le_of_le_one zero_le (min_le_right _ _) hn).trans (min_le_left _ _)
    _ ≤ ε := ENNReal.mul_div_le
