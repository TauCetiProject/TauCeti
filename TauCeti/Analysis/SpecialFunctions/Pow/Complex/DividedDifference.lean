/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Normed.Field.DivMul

/-!
# Divided differences of complex powers

At a short relative step, the quotient `(r^z - 1) / z` is small at both low and
high frequencies when `Re z ≤ 1`. The weight scale `T` interpolates the estimates.
-/

public section

open Complex

namespace TauCeti

/-- The divided difference of a power on a short multiplicative interval.
The real-part restriction controls low frequencies and the denominator
supplies the decay at high frequencies. -/
theorem norm_cpow_sub_one_div_le_of_mul_sub_le_one {r T : ℝ} {z : ℂ}
    (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T) (hstep : T * (r - 1) ≤ 1)
    (hz : z.re ≤ 1) :
    ‖((r : ℂ) ^ z - 1) / z‖ ≤ 4 / (T + |z.im|) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hnear : ‖((r : ℂ) ^ z - 1) / z‖ ≤ r - 1 := by
    simpa using norm_sub_cpow_div_le_sub_rpow_div (a := 1) le_rfl hr one_ne_zero hz
  have hfar : ‖(r : ℂ) ^ z - 1‖ ≤ 3 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one, norm_cpow_eq_rpow_re_of_pos hr₀]
    have h := Real.rpow_le_rpow_of_exponent_le hr hz
    rw [Real.rpow_one] at h
    linarith
  apply (le_div_iff₀ (by positivity : 0 < T + |z.im|)).2
  rw [mul_add]
  have hl := (mul_le_mul_of_nonneg_right hnear hT.le).trans ((mul_comm _ _).le.trans hstep)
  have hh : ‖((r : ℂ) ^ z - 1) / z‖ * |z.im| ≤ 3 := by
    refine (mul_le_mul_of_nonneg_left (abs_im_le_norm z) (norm_nonneg _)).trans ?_
    exact (norm_div_mul_norm_le ((r : ℂ) ^ z - 1) z).trans hfar
  linarith

/-- The geometric second difference of a bare complex power factors into
the two differences at `z` and `z - 1`. -/
theorem cpow_geometricSecondDiff_eq_mul {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (z : ℂ) :
    ((x * r * r : ℝ) : ℂ) ^ z - (1 + r : ℂ) * ((x * r : ℝ) : ℂ) ^ z + r * (x : ℂ) ^ z =
      (x : ℂ) ^ z * ((r : ℂ) ^ z - 1) * r * ((r : ℂ) ^ (z - 1) - 1) := by
  have h₁ : ((x * r : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (r : ℂ) ^ z := by
    rw [ofReal_mul, ofReal_mul_cpow hx.le]
  have h₂ : ((x * r * r : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (r : ℂ) ^ z * (r : ℂ) ^ z := by
    rw [ofReal_mul, ofReal_mul_cpow (mul_pos hx hr).le, h₁]
  have he : (r : ℂ) * ((r : ℂ) ^ (z - 1) - 1) = (r : ℂ) ^ z - r := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr hr.ne'), cpow_one, mul_sub, mul_div_cancel₀ _
      (ofReal_ne_zero.mpr hr.ne'), mul_one]
  rw [h₂, h₁, mul_assoc _ (r : ℂ), he]
  ring

end TauCeti
