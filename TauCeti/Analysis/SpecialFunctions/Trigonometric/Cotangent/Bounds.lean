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

On `(0, π/2]` the cotangent is at least `1/x - x/2` (`Real.inv_sub_div_two_le_cot`): the first
two terms of its Laurent expansion `1/x - x/3 - ⋯` at `0`, with the second weakened. It follows
from `cos x ≥ 1 - x²/2` and `0 < sin x ≤ x` when `x² ≤ 2`, and from `cot x ≥ 0` otherwise. Summed
over the half angles of the Chebyshev points, it bounds their Lebesgue function at `1` from below
by a multiple of `log n`.

In the other direction, `cot x ≤ 1/x` on `(0, π)` (`Real.cot_le_inv`), and the first two terms
of the expansion are an upper bound on `(0, 1]`: `x cot x ≤ 1 - x²/3`
(`Real.mul_cot_le_one_sub_sq_div_three`). These bound the cut integrals of squared and fourth
powers of cosecant, such as those in the weighted Hilbert inequality.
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

/-- On `(0, π)`, the cotangent is at most `1/x`. -/
theorem cot_le_inv {x : ℝ} (hx₀ : 0 < x) (hx : x < π) : cot x ≤ x⁻¹ := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ hx
  rw [cot_eq_cos_div_sin, div_le_iff₀ hsin, inv_mul_eq_div, le_div_iff₀ hx₀]
  rcases lt_or_ge x (π / 2) with hx2 | hx2
  · have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx2⟩
    have ht := le_tan hx₀.le hx2
    rw [tan_eq_sin_div_cos, le_div_iff₀ hcos] at ht
    linarith
  · have hcos : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hx2 (by linarith [pi_pos])
    nlinarith

/-- On `(0, 1]`, `x cot x` is at most `1 - x²/3`, the first two terms of its Taylor expansion. -/
theorem mul_cot_le_one_sub_sq_div_three {x : ℝ} (hx₀ : 0 < x) (hx : x ≤ 1) :
    x * cot x ≤ 1 - x ^ 2 / 3 := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx₀ (by linarith [two_le_pi])
  have hcos : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
    have h := (abs_le.mp (cos_bound (abs_le.mpr ⟨by linarith, hx⟩))).2
    rw [abs_of_pos hx₀] at h
    linarith
  have hsin' := sin_ge_sub_cube hx₀.le
  rw [cot_eq_cos_div_sin, mul_div_assoc', div_le_iff₀ hsin]
  have h3 : 0 ≤ 1 - x ^ 2 / 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsin' h3, mul_le_mul_of_nonneg_left hcos hx₀.le,
    pow_pos hx₀ 5, pow_le_one₀ hx₀.le hx (n := 2)]

end Real
