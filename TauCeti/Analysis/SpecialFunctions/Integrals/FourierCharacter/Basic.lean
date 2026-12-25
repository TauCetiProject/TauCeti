/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The integral of a Fourier character over a period

This file records the elementary angular integral
`∫ θ in a..a + 2π, exp (k θ i) = if k = 0 then 2π else 0` for an integer `k`, the orthogonality of
the Fourier characters over a period, and its case `[-π, π]`. It has only light imports, so that
polar-coordinate and probabilistic clients can use it without the broader interval-integral
library of `TauCeti.Analysis.SpecialFunctions.Integrals.Basic`.

## Main results

* `TauCeti.integral_add_two_pi_cexp_intCast_mul_mul_I`: `∫ θ in a..a + 2π, exp (k θ i)` is `2π`
  for integer `k = 0` and `0` otherwise.
* `TauCeti.integral_cexp_intCast_mul_mul_I`: `∫ θ in -π..π, exp (k θ i)` is `2π` for integer
  `k = 0` and `0` otherwise.
* `TauCeti.integral_add_one_cexp_two_pi_mul_I_mul_intCast_mul`: in the unit-period normalization,
  `∫ t in a..a + 1, exp (2πi k t)` is `1` for integer `k = 0` and `0` otherwise.
-/

public section

namespace TauCeti

/-- The integral of the Fourier character `θ ↦ exp (k θ i)` over a period `[a, a + 2π]`, for an
integer `k`: it is `2π` when `k = 0`, and vanishes otherwise because `exp (k θ i)` has period
`2π`. -/
theorem integral_add_two_pi_cexp_intCast_mul_mul_I (k : ℤ) (a : ℝ) :
    ∫ θ in a..a + 2 * Real.pi, Complex.exp (k * θ * Complex.I) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      add_sub_cancel_left, Complex.real_smul, mul_one, ↓reduceIte]
    push_cast
    ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hper : Complex.exp (k * Complex.I * ((a + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (k * Complex.I * a) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, by push_cast; ring⟩
    simp_rw [mul_right_comm _ _ Complex.I]
    rw [integral_exp_mul_complex hc, ite_eq_right hk, hper, sub_self, zero_div]

/-- The integral of the Fourier character `θ ↦ exp (k θ i)` over `[-π, π]`, for an integer `k`: it
is `2π` when `k = 0`, and vanishes otherwise. -/
theorem integral_cexp_intCast_mul_mul_I (k : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Complex.exp (k * θ * Complex.I) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    integral_add_two_pi_cexp_intCast_mul_mul_I k (-Real.pi)

/-- The integral of the unit-period Fourier character `t ↦ exp (2πi k t)` over a period
`[a, a + 1]`, for an integer `k`: it is `1` when `k = 0`, and vanishes otherwise. -/
theorem integral_add_one_cexp_two_pi_mul_I_mul_intCast_mul (k : ℤ) (a : ℝ) :
    ∫ t in a..a + 1, Complex.exp (2 * Real.pi * Complex.I * k * t) = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hc : 2 * Real.pi * Complex.I * k ≠ 0 := by
      simp [hk, Real.pi_ne_zero, Complex.I_ne_zero]
    have hper : Complex.exp (2 * Real.pi * Complex.I * k * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * k * a) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, by push_cast; ring⟩
    rw [integral_exp_mul_complex hc, ite_eq_right hk, hper, sub_self, zero_div]

end TauCeti
