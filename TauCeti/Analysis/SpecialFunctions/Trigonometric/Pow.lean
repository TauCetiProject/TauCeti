/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.IPow
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# Principal powers and square roots of trigonometric expressions on vertical strips
-/

public section

namespace Complex

open scoped Real

variable {z : ℂ}

/-- For `|Re z| < π`, `(cos z + i sin z)^s = e^{i s z}`. -/
theorem cos_add_I_mul_sin_cpow (hz : |z.re| < π) (s : ℂ) :
    (cos z + I * sin z) ^ s = exp (s * z * I) := by
  have h := abs_lt.1 hz
  rw [mul_comm I, cos_add_sin_I, TauCeti.exp_cpow (by simpa using h.1) (by simpa using h.2.le),
    mul_assoc]

/-- For `|Re z| < π`, `(cos z − i sin z)^s = e^{−i s z}`. -/
theorem cos_sub_I_mul_sin_cpow (hz : |z.re| < π) (s : ℂ) :
    (cos z - I * sin z) ^ s = exp (-(s * z) * I) := by
  simpa [← sub_eq_add_neg] using cos_add_I_mul_sin_cpow (z := -z) (by simpa using hz) s

/-- The Pythagorean identity in terms of `i sin z`. -/
theorem one_add_I_mul_sin_sq (z : ℂ) : 1 + (I * sin z) ^ 2 = cos z ^ 2 := by
  rw [I_mul_sq, ← sub_eq_add_neg, cos_sq']

/-- For `|Re z| < π/2`, the point `i sin z` lies in the domain `1 + w² ∈ slitPlane`. -/
theorem one_add_I_mul_sin_sq_mem_slitPlane (hz : |z.re| < π / 2) :
    1 + (I * sin z) ^ 2 ∈ slitPlane := by
  rw [one_add_I_mul_sin_sq, sq]
  exact TauCeti.mul_mem_slitPlane_of_re_pos (cos_re_pos (abs_lt.1 hz)) (cos_re_pos (abs_lt.1 hz))

/-- The principal square root recovers cosine on the central strip. -/
theorem sqrt_one_add_I_mul_sin_sq (hz : |z.re| < π / 2) :
    sqrt (1 + (I * sin z) ^ 2) = cos z := by
  rw [one_add_I_mul_sin_sq, sqrt_sq_of_re_pos (cos_re_pos (abs_lt.1 hz))]

/-- For `|Re z| < π/2`, `1 + tan² z = cos⁻² z` lies in the slit plane. -/
theorem one_sub_I_mul_tan_sq_mem_slitPlane (hz : |z.re| < π / 2) :
    1 - (I * tan z) ^ 2 ∈ slitPlane := by
  have hc := cos_re_pos (abs_lt.1 hz)
  rw [I_mul_sq, sub_neg_eq_add, ← inv_mem_slitPlane_iff,
    inv_one_add_tan_sq (ne_zero_of_re_pos hc), sq]
  exact TauCeti.mul_mem_slitPlane_of_re_pos hc hc

/-- For `|Re z| < π/2`, `(1 + i tan z)^s = e^{i s z} / cos^s z`. -/
theorem one_add_I_mul_tan_cpow (hz : |z.re| < π / 2) (s : ℂ) :
    (1 + I * tan z) ^ s = exp (s * z * I) / cos z ^ s := by
  have hc := cos_re_pos (abs_lt.1 hz)
  have hre : 0 ≤ (cos z + I * sin z).re := by
    rw [mul_comm I, cos_add_sin_I]
    exact (re_exp_pos_of_abs_im_lt (x := z * I) (by simpa using hz)).le
  rw [← cos_add_I_mul_sin_cpow (hz.trans (half_lt_self Real.pi_pos)),
    ← TauCeti.div_cpow_of_re_nonneg_of_re_pos hre hc, add_div,
    div_self (ne_zero_of_re_pos hc), mul_div_assoc, ← tan_eq_sin_div_cos]

/-- For `|Re z| < π/2`, `(1 − i tan z)^s = e^{−i s z} / cos^s z`. -/
theorem one_sub_I_mul_tan_cpow (hz : |z.re| < π / 2) (s : ℂ) :
    (1 - I * tan z) ^ s = exp (-(s * z) * I) / cos z ^ s := by
  simpa [← sub_eq_add_neg] using one_add_I_mul_tan_cpow (z := -z) (by simpa using hz) s

end Complex
