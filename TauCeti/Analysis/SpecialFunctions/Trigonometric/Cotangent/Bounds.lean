/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bounds for the real cotangent

On `(0, π]` the cotangent is less than `1/x` (`Real.cot_lt_inv`): on `(0, π/2)` this is Mathlib's
`x < tan x` (`Real.lt_tan`), and on `[π/2, π]` the cotangent is not positive.

On `(0, π/2]` the cotangent is at least `1/x - x/2` (`Real.inv_sub_div_two_le_cot`): the first
two terms of its Laurent expansion `1/x - x/3 - ⋯` at `0`, with the second weakened. It follows
from `cos x ≥ 1 - x²/2` and `0 < sin x ≤ x` when `x² ≤ 2`, and from `cot x ≥ 0` otherwise. Summed
over the half angles of the Chebyshev points, it bounds their Lebesgue function at `1` from below
by a multiple of `log n`, while `Real.cot_lt_inv` bounds it from above by a multiple of
`log n` plus a constant.
-/

public section

open Set

namespace Real

/-- On `(0, π]`, the cotangent is less than `1/x`. At `π` the cotangent takes the junk value
`cos π / sin π = 0`. -/
theorem cot_lt_inv {x : ℝ} (hx₀ : 0 < x) (hx : x ≤ π) : cot x < x⁻¹ := by
  rcases lt_or_ge x (π / 2) with hx2 | hx2
  · rw [← tan_inv_eq_cot]
    exact inv_strictAnti₀ hx₀ (lt_tan hx₀ hx2)
  · -- Here `cos x ≤ 0 ≤ sin x`, so `cot x ≤ 0 < 1/x`.
    rw [cot_eq_cos_div_sin]
    exact (div_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_pi_div_two_le_of_le hx2
      (by linarith [pi_pos])) (sin_nonneg_of_nonneg_of_le_pi hx₀.le hx)).trans_lt
      (inv_pos.2 hx₀)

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

end Real
