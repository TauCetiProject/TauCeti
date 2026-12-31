/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv

/-!
# Comparing ratios in `ℝ≥0∞`

A bound on a ratio transfers across multiplicative comparisons of its numerator and denominator.
This lets one compare optimal constants defined as suprema of ratios even when a multiplier
vanishes or the quantities being compared are infinite.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- Transport a ratio bound along comparisons of the numerator and denominator. The
denominator multiplier must be finite. If it vanishes, the numerator `b` of the known ratio
must vanish too. -/
theorem div_le_mul_mul_of_le_mul {a b c d A B C : ℝ≥0∞}
    (ha : a ≤ A * b) (hd : d ≤ B * c) (h : b / d ≤ C) (hB : B ≠ ∞)
    (h₀ : B = 0 → b = 0) : a / c ≤ A * B * C := by
  rcases eq_or_ne B 0 with hB₀ | hB₀
  · have ha₀ : a = 0 := by simpa [h₀ hB₀] using ha
    simp [ha₀]
  calc a / c ≤ A * b / c := ENNReal.div_le_div_right ha _
    _ = A * B * (b / (B * c)) := by
      rw [mul_div_assoc, ← ENNReal.mul_div_mul_left _ _ hB₀ hB, mul_div_assoc, mul_assoc]
    _ ≤ A * B * C := mul_le_mul_right ((ENNReal.div_le_div_left hd _).trans h) _

end ENNReal
