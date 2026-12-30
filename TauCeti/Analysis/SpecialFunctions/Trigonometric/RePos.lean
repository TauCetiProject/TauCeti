/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Regions where complex trigonometric and hyperbolic functions have positive real part

The real part of `sin z` is `sin (Re z) cosh (Im z)` and that of `sinh z` is
`sinh (Re z) cos (Im z)`. Hence `sin` maps the strip `0 < Re z < π`, and `sinh` maps the half-strip
`0 < Re z`, `|Im z| < π / 2`, into the open right half-plane, where principal powers are
multiplicative. The quotient `cosh z / sinh z` has real part
`sinh (Re z) cosh (Re z) / |sinh z|²`, which is positive for `Re z > 0`.

## Main results

* `Complex.sin_re_pos`: `0 < Re (sin z)` for `0 < Re z < π`.
* `Complex.sinh_re_pos`: `0 < Re (sinh z)` for `0 < Re z` and `|Im z| < π / 2`.
* `Complex.cosh_div_sinh_re_pos`: `0 < Re (cosh z / sinh z)` for `0 < Re z`.
-/

public section

open Real

namespace Complex

/-- On the open strip `0 < Re z < π` the complex sine has positive real part. -/
theorem sin_re_pos {z : ℂ} (h₀ : 0 < z.re) (hπ : z.re < π) : 0 < (sin z).re := by
  have h : (sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [sin_eq, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh]
    simp only [← ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  rw [h]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h₀ hπ) (Real.cosh_pos _)

/-- On the open half-strip `0 < Re z`, `|Im z| < π / 2` the complex hyperbolic sine has positive
real part. -/
theorem sinh_re_pos {z : ℂ} (h₀ : 0 < z.re) (hz : |z.im| < π / 2) : 0 < (sinh z).re := by
  have h : (sinh z).re = Real.sinh z.re * Real.cos z.im := by
    conv_lhs => rw [← re_add_im z, sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sin,
      ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh, ← mul_assoc]
    simp only [← ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  rw [h]
  exact mul_pos (Real.sinh_pos_iff.2 h₀) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hz))

/-- On the open right half-plane the complex hyperbolic cotangent `cosh z / sinh z` has positive
real part. -/
theorem cosh_div_sinh_re_pos {z : ℂ} (h₀ : 0 < z.re) : 0 < (cosh z / sinh z).re := by
  have hc : cosh z = ⟨Real.cosh z.re * Real.cos z.im, Real.sinh z.re * Real.sin z.im⟩ := by
    conv_lhs => rw [← re_add_im z, cosh_add, sinh_mul_I, cosh_mul_I]
    rw [mk_eq_add_mul_I]
    push_cast
    ring
  have hs : sinh z = ⟨Real.sinh z.re * Real.cos z.im, Real.cosh z.re * Real.sin z.im⟩ := by
    conv_lhs => rw [← re_add_im z, sinh_add, sinh_mul_I, cosh_mul_I]
    rw [mk_eq_add_mul_I]
    push_cast
    ring
  have hsinh := Real.sinh_pos_iff.2 h₀
  have hcosh := Real.cosh_pos z.re
  have hs₀ : sinh z ≠ 0 := fun h => by
    have h₁ := congrArg re h
    have h₂ := congrArg im h
    rw [hs] at h₁ h₂
    have hcos : Real.cos z.im = 0 := (mul_eq_zero.1 h₁).resolve_left hsinh.ne'
    have hsin : Real.sin z.im = 0 := (mul_eq_zero.1 h₂).resolve_left hcosh.ne'
    simpa [hcos, hsin] using Real.sin_sq_add_cos_sq z.im
  rw [div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 hs₀)
  rw [hc, hs]
  linear_combination mul_pos hsinh hcosh -
    Real.sinh z.re * Real.cosh z.re * Real.sin_sq_add_cos_sq z.im

end Complex
