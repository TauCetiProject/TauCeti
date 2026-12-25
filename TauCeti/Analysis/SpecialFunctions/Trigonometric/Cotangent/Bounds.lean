/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bounds for the real cotangent near its pole

On `(0, π/2]` the cotangent is at least `1/x - x/2` (`Real.inv_sub_div_two_le_cot`): the first
two terms of its Laurent expansion `1/x - x/3 - ⋯` at `0`, with the second weakened. It follows
from `cos x ≥ 1 - x²/2` and `0 < sin x ≤ x` when `x² ≤ 2`, and from `cot x ≥ 0` otherwise. Summed
over the half angles of the Chebyshev points, it bounds their Lebesgue function at `1` from below
by a multiple of `log n`.

In the other direction `|cot x| ≤ |x|⁻¹` for `|x| ≤ π/2` (`Real.abs_cot_le_inv_abs`), since
`x ≤ tan x` on `[0, π/2)`; at `x = 0` both sides are the junk value `0`.
This bound sharpens a lemma of the closed Tau Ceti PR #62527 by bjbraams
(<https://github.com/TauCetiProject/TauCeti/pull/62527>).
-/

public section

open Set

namespace Real

/-- On `(0, π/2]`, the cotangent is at least `1/x - x/2`. -/
theorem inv_sub_div_two_le_cot {x : ℝ} (hx₀ : 0 < x) (hx : x ≤ π / 2) : x⁻¹ - x / 2 ≤ cot x := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ (by linarith [pi_pos])
  rw [cot_eq_cos_div_sin, le_div_iff₀ hsin]
  rcases le_total (x ^ 2) 2 with hx2 | hx2
  · -- Here `1 - x²/2 ≥ 0`, so `(1/x - x/2) sin x = (1 - x²/2) (sin x / x) ≤ 1 - x²/2 ≤ cos x`.
    have hsx : sin x ≤ x := sin_le hx₀.le
    calc (x⁻¹ - x / 2) * sin x = (1 - x ^ 2 / 2) * (sin x / x) := by field_simp
      _ ≤ (1 - x ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hx₀).2 hsx) (by linarith)
      _ ≤ cos x := by rw [mul_one]; exact one_sub_sq_div_two_le_cos
  · -- Here `1/x - x/2 ≤ 0 ≤ cos x`.
    have hneg : x⁻¹ - x / 2 ≤ 0 := by
      rw [sub_nonpos, inv_le_iff_one_le_mul₀ hx₀]
      nlinarith
    exact (mul_nonpos_of_nonpos_of_nonneg hneg hsin.le).trans
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx⟩)

/-- For `|x| ≤ π/2`, the cotangent is at most `1/x` in absolute value. At `x = 0` both sides
are `0`. -/
theorem abs_cot_le_inv_abs {x : ℝ} (hx : |x| ≤ π / 2) : |cot x| ≤ |x|⁻¹ := by
  -- Both sides are even in `x`.
  wlog hx₀ : 0 ≤ x generalizing x
  · simpa [cot_eq_cos_div_sin, div_neg] using
      this (x := -x) (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg hx₀] at hx ⊢
  rcases hx₀.eq_or_lt with rfl | hpos
  · simp [cot_eq_cos_div_sin]
  rcases hx.eq_or_lt with rfl | hlt
  · simpa [cot_eq_cos_div_sin] using div_nonneg zero_le_two pi_pos.le
  · rw [← tan_inv_eq_cot, abs_inv]
    exact inv_anti₀ hpos ((le_tan hx₀ hlt).trans (le_abs_self _))

end Real
