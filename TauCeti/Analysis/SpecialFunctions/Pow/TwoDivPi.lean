/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The principal square roots of `2 / (π z)` and `π / (2 z)`

The factor `(2/(πz))^{1/2}`, with the principal power, appears in the elementary forms of the
Bessel and Struve functions of half-odd order (DLMF 10.16.1, 10.39.1, 11.4.5). This file
rewrites it as `1 / (√π (z/2)^{1/2})` off the negative real axis, and as the real square root
`√(2/(πx))` on the nonnegative real axis, and relates it to the factor `(π/(2z))^{1/2}` of
DLMF 10.39.2. The factor `(π/(2z))^{1/2}` of the spherical Bessel functions (DLMF 10.47.3–10.47.9)
absorbs a half-odd power of `z/2` on the slit plane:
`(π/(2z))^{1/2} (z/2)^{μ + 1/2} = (√π/2) (z/2)^μ`.

It also relates the constants `√(2π)` and `√(2/π)`.

## Main results

* `Real.sqrt_two_div_pi_mul_sqrt_two_mul_pi`: `√(2/π) √(2π) = 2`;
* `Complex.ofReal_sqrt_two_mul_pi`: `√(2π) = √(2/π) π`;
* `Complex.two_div_pi_mul_cpow_one_half`: `(2/(πz))^{1/2} = 1 / (√π (z/2)^{1/2})` for
  `arg z ≠ π`;
* `Complex.two_div_pi_mul_cpow_one_half_eq_exp`: `(2/(πz))^{1/2} = (2/√π) e^{-log(2z)/2}` for
  `z ≠ 0` and `arg z ≠ π`;
* `Complex.norm_two_div_pi_mul_cpow_one_half`: `‖(2/(πz))^{1/2}‖ = (2/π)^{1/2} ‖z‖^{-1/2}`;
* `Complex.two_div_pi_mul_ofReal_cpow_one_half`: `(2/(πx))^{1/2} = √(2/(πx))` for real `x ≥ 0`;
* `Complex.pi_div_two_mul_cpow_one_half`: `(π/(2z))^{1/2} = (π/2) (2/(πz))^{1/2}` for every `z`,
  relating it to the factor of the modified Bessel function `K_{1/2}` (DLMF 10.39.2);
* `Complex.pi_div_two_mul_cpow_one_half_mul_cpow`:
  `(π/(2z))^{1/2} (z/2)^{μ + 1/2} = (√π/2) (z/2)^μ` on the slit plane.
-/

public section

open scoped Real

/-- The normalizing constants `√(2/π)` and `√(2π)` have product `2`. -/
theorem Real.sqrt_two_div_pi_mul_sqrt_two_mul_pi : √(2 / π) * √(2 * π) = 2 := by
  rw [← Real.sqrt_mul (by positivity), show 2 / π * (2 * π) = 2 ^ 2 by field_simp,
    Real.sqrt_sq zero_le_two]

namespace Complex

/-- The normalizing constants `√(2π)` and `√(2/π)` differ by the factor `π`, as complex numbers. -/
theorem ofReal_sqrt_two_mul_pi : (√(2 * π) : ℂ) = √(2 / π) * π := by
  rw [← ofReal_mul]
  congr 1
  rw [show 2 * π = 2 / π * π ^ 2 by field_simp, Real.sqrt_mul (by positivity),
    Real.sqrt_sq Real.pi_pos.le]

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

/-- Off the negative real axis and away from `0`, `(2/(πz))^{1/2} = (2/√π) e^{-log(2z)/2}`, with
principal powers and the principal logarithm. -/
theorem two_div_pi_mul_cpow_one_half_eq_exp {z : ℂ} (hz0 : z ≠ 0) (hz : z.arg ≠ π) :
    (2 / (π * z)) ^ (1 / 2 : ℂ) = 2 / √π * exp (-(log (2 * z) / 2)) := by
  have h4 : ((1 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 / 2 := by
    rw [← ofReal_sqrt_eq_cpow (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have h : (z / 2) ^ (1 / 2 : ℂ) = 1 / 2 * exp (log (2 * z) / 2) := by
    rw [show z / 2 = ((1 / 4 : ℝ) : ℂ) * (2 * z) by push_cast; ring,
      ofReal_mul_cpow (by norm_num), h4, cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hz0),
      ← div_eq_mul_one_div]
  rw [two_div_pi_mul_cpow_one_half hz, h, exp_neg]
  field_simp

/-- The modulus of the principal power: `‖(2/(πz))^{1/2}‖ = (2/π)^{1/2} ‖z‖^{-1/2}`, for every
`z`; at `z = 0` both sides are `0`. -/
theorem norm_two_div_pi_mul_cpow_one_half (z : ℂ) :
    ‖(2 / (π * z)) ^ (1 / 2 : ℂ)‖ = (2 / π) ^ (1 / 2 : ℝ) * ‖z‖ ^ (-(1 / 2) : ℝ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real,
    Real.rpow_neg (norm_nonneg z), ← Real.inv_rpow (norm_nonneg z),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  simp [abs_of_pos Real.pi_pos]
  ring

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

/-- On the slit plane, `(π/(2z))^{1/2} (z/2)^{μ + 1/2} = (√π/2) (z/2)^μ` with principal powers:
this is how the factor `(π/(2z))^{1/2}` of DLMF 10.47.3–10.47.9 absorbs the half-odd part of a
power of `z/2`. -/
theorem pi_div_two_mul_cpow_one_half_mul_cpow {z : ℂ} (hz : z ∈ slitPlane) (μ : ℂ) :
    (π / (2 * z)) ^ (1 / 2 : ℂ) * (z / 2) ^ (μ + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) / 2 * (z / 2) ^ μ := by
  have hz₀ := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz₀ two_ne_zero
  have harg : (z / 2).arg ≠ π := by simpa only [arg_div_ofNat] using slitPlane_arg_ne_pi hz
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hz2)
  -- `π/(2z) = (π/4)/(z/2)` and `(π/4)^{1/2} = √π/2`
  have h := TauCeti.one_div_cpow_mul_ofReal_rpow harg (by positivity : (0 : ℝ) ≤ π / 4) (1 / 2)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]] at h
  have hbase : (π : ℂ) / 4 / (z / 2) = π / (2 * z) := by
    field_simp
    ring
  norm_num only [ofReal_div, ofReal_ofNat, ofReal_one, hbase] at h
  rw [cpow_add _ _ hz2, ← h]
  field_simp

end Complex
