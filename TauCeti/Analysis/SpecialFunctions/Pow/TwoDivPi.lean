/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The principal square root of `2 / (π z)`

The factor `(2/(πz))^{1/2}`, with the principal power, appears in the elementary forms of the
Bessel and Struve functions of half-odd order (DLMF 10.16.1, 10.39.1, 11.4.5). This file
rewrites it as `1 / (√π (z/2)^{1/2})` off the negative real axis, and as the real square root
`√(2/(πx))` on the nonnegative real axis, and relates it to the factor `(π/(2z))^{1/2}` of
DLMF 10.39.2.

## Main results

* `Complex.two_div_pi_mul_cpow_one_half`: `(2/(πz))^{1/2} = 1 / (√π (z/2)^{1/2})` for
  `arg z ≠ π`;
* `Complex.two_div_pi_mul_ofReal_cpow_one_half`: `(2/(πx))^{1/2} = √(2/(πx))` for real `x ≥ 0`;
* `Complex.pi_div_two_mul_cpow_one_half`: `(π/(2z))^{1/2} = (π/2) (2/(πz))^{1/2}` for every `z`,
  relating it to the factor of the modified Bessel function `K_{1/2}` (DLMF 10.39.2).
-/

public section

open scoped Real

namespace Complex

/-- Off the negative real axis, `(2/(πz))^{1/2} = 1 / (√π (z / 2)^{1/2})`, with principal powers;
at `z = 0` both sides are `0`. -/
theorem two_div_pi_mul_cpow_one_half {z : ℂ} (hz : z.arg ≠ π) :
    (2 / (π * z)) ^ (1 / 2 : ℂ) = 1 / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · simp
  have harg : (z / 2).arg ≠ π := by simpa only [arg_div_ofNat] using hz
  have hbase : 2 / (π * z) = ((π⁻¹ : ℝ) : ℂ) / (z / 2) := by
    push_cast
    field_simp [hz₀, ofReal_ne_zero.mpr Real.pi_ne_zero]
  have h := TauCeti.one_div_cpow_mul_ofReal_rpow harg (inv_nonneg.mpr Real.pi_pos.le) (1 / 2)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv] at h
  norm_num only [ofReal_div, ofReal_one, ofReal_ofNat] at h
  rw [hbase, ← h]
  simp only [one_div, ← mul_inv, mul_comm]

/-- On the nonnegative real axis, the principal power `(2/(πx))^{1/2}` is the real square root
`√(2/(πx))`. -/
theorem two_div_pi_mul_ofReal_cpow_one_half {x : ℝ} (hx : 0 ≤ x) :
    (2 / (π * (x : ℂ))) ^ (1 / 2 : ℂ) = (√(2 / (π * x)) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  norm_num only [ofReal_div, ofReal_one, ofReal_ofNat, ofReal_mul]

/-- `(π/(2z))^{1/2} = (π/2) (2/(πz))^{1/2}` with principal powers, for every `z`: the two bases
differ by the positive factor `(2/π)²`. -/
theorem pi_div_two_mul_cpow_one_half (z : ℂ) :
    (π / (2 * z)) ^ (1 / 2 : ℂ) = π / 2 * (2 / (π * z)) ^ (1 / 2 : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha : (0 : ℝ) ≤ (2 / π) ^ 2 := sq_nonneg _
  have hbase : 2 / (π * z) = (((2 / π) ^ 2 : ℝ) : ℂ) * (π / (2 * z)) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    push_cast
    field_simp
  have hsqrt : (((2 / π) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 / π := by
    have h : (((2 / π) ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((2 / π : ℝ) : ℂ) := by
      rw [← ofReal_cpow ha, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using h
  rw [hbase, ofReal_mul_cpow ha, hsqrt]
  field_simp

end Complex
