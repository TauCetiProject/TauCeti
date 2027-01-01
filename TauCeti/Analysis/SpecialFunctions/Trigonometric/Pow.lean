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

On `|Re z| < π/2`, the positive real part of `cos z` makes it the principal square root of
`1 + (i sin z)²` and keeps `1 − (i tan z)² = 1 / cos² z` in the slit plane. Thus the
substitutions `i sin z` and `i tan z` preserve the principal branch in the Gauss hypergeometric
evaluations. The powers of `cos z ± i sin z` use the wider strips where `±Re z ∈ (−π, π]`.

For real `x ∈ (-π, π)`, `Complex.one_add_exp_cpow` expresses the principal power of
`1 + exp (i x)` through the power of `2 cos (x / 2)`.
-/

public section

namespace Complex

open scoped Real

variable {z : ℂ}

/-- For `−π < Re z ≤ π`, `(cos z + i sin z)^s = e^{i s z}`. -/
theorem cos_add_I_mul_sin_cpow (hz : z.re ∈ Set.Ioc (-π) π) (s : ℂ) :
    (cos z + I * sin z) ^ s = exp (s * z * I) := by
  rw [mul_comm I, cos_add_sin_I, TauCeti.exp_cpow (by simpa using hz.1) (by simpa using hz.2),
    mul_assoc]

/-- For `−π ≤ Re z < π`, `(cos z − i sin z)^s = e^{−i s z}`. -/
theorem cos_sub_I_mul_sin_cpow (hz : z.re ∈ Set.Ico (-π) π) (s : ℂ) :
    (cos z - I * sin z) ^ s = exp (-(s * z) * I) := by
  simpa [← sub_eq_add_neg] using
    cos_add_I_mul_sin_cpow (z := -z) ⟨by simpa using neg_lt_neg hz.2,
      by simpa using neg_le_neg hz.1⟩ s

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
  have h : z.re ∈ Set.Ioo (-π) π := abs_lt.mp (hz.trans (half_lt_self Real.pi_pos))
  rw [← cos_add_I_mul_sin_cpow (Set.mem_Ioc_of_Ioo h),
    ← TauCeti.div_cpow_of_re_nonneg_of_re_pos hre hc, add_div,
    div_self (ne_zero_of_re_pos hc), mul_div_assoc, ← tan_eq_sin_div_cos]

/-- For `|Re z| < π/2`, `(1 − i tan z)^s = e^{−i s z} / cos^s z`. -/
theorem one_sub_I_mul_tan_cpow (hz : |z.re| < π / 2) (s : ℂ) :
    (1 - I * tan z) ^ s = exp (-(s * z) * I) / cos z ^ s := by
  simpa [← sub_eq_add_neg] using one_add_I_mul_tan_cpow (z := -z) (by simpa using hz) s

/-- The principal power of `1 + exp (i x)` for `x ∈ (-π, π)`. -/
theorem one_add_exp_cpow {x : ℝ} (hx : x ∈ Set.Ioo (-π) π) (α : ℂ) :
    (1 + cexp (I * x)) ^ α =
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) ^ α * cexp (I * ((x / 2 : ℝ) : ℂ) * α) := by
  have hp : 0 < 2 * Real.cos (x / 2) := by
    have : 0 < Real.cos (x / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [hx.1, hx.2]
    linarith
  have hp' : ((2 * Real.cos (x / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hlog : log (cexp (I * ((x / 2 : ℝ) : ℂ))) = I * ((x / 2 : ℝ) : ℂ) := by
    apply log_exp <;> simp <;> linarith [hx.1, hx.2, Real.pi_pos]
  have he : 1 + cexp (I * x) =
      ((2 * Real.cos (x / 2) : ℝ) : ℂ) * cexp (I * ((x / 2 : ℝ) : ℂ)) := by
    have h := one_add_exp_two_mul_I_mul ((x : ℂ) / 2)
    rw [show 2 * I * ((x : ℂ) / 2) = I * x by ring] at h
    rw [h]
    push_cast
    ring
  rw [he, cpow_def_of_ne_zero (mul_ne_zero hp' (exp_ne_zero _)),
    cpow_def_of_ne_zero hp', log_ofReal_mul hp (exp_ne_zero _), hlog, ← exp_add,
    ofReal_log hp.le]
  congr 1
  ring

end Complex
