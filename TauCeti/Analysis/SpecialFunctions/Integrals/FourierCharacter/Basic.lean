/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Integrals of Fourier characters over a period and over bounded intervals

This file records the elementary angular integral
`∫ θ in a..a + 2π, exp (k θ i) = if k = 0 then 2π else 0` for an integer `k`, the orthogonality of
the Fourier characters over a period, and its case `[-π, π]`. For an arbitrary real frequency, it
evaluates the integral over any interval `[a, b]` in terms of `Real.sinc`, with the cases `[-r, r]`
and `[0, 1]` recorded separately. It has only light imports, so that polar-coordinate and
probabilistic clients can use it without the broader interval-integral library of
`TauCeti.Analysis.SpecialFunctions.Integrals.Basic`.

## Main results

* `TauCeti.integral_add_two_pi_cexp_intCast_mul_mul_I`: `∫ θ in a..a + 2π, exp (k θ i)` is `2π`
  for integer `k = 0` and `0` otherwise.
* `TauCeti.integral_cexp_intCast_mul_mul_I`: `∫ θ in -π..π, exp (k θ i)` is `2π` for integer
  `k = 0` and `0` otherwise.
* `TauCeti.integral_add_one_cexp_two_pi_mul_I_mul_intCast_mul`: in the unit-period normalization,
  `∫ t in a..a + 1, exp (2πi k t)` is `1` for integer `k = 0` and `0` otherwise.
* `Real.integral_exp_mul_mul_I_eq_exp_mul_sinc`:
  `∫ x in a..b, exp (c x i) = (b - a) exp (c (a + b) / 2 i) sinc (c (b - a) / 2)` for real `c`.
* `Real.integral_exp_mul_mul_I_eq_sinc`: `∫ x in -r..r, exp (b x i) = 2 r sinc (r b)` for real `b`
  and `r`.
* `Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc`:
  `∫ x in 0..1, exp (2 θ i x) = exp (θ i) sinc θ` for real `θ`.

For nonzero complex `μ`, `Complex.integral_Ioo_cexp_I_mul` evaluates the normalized integral
of `exp (i μ x)` over `(-π, π)` as `sin (π μ) / (π μ)`.
-/

public section

namespace Real

open Complex (I ofReal_ne_zero real_smul)

/-- The integral of `x ↦ exp (c i x)` over `[a, b]` is the length `b - a`, times the value of the
integrand at the midpoint, times `sinc (c (b - a) / 2)`. -/
theorem integral_exp_mul_mul_I_eq_exp_mul_sinc (a b c : ℝ) :
    ∫ x in a..b, Complex.exp (c * x * I) =
      (b - a) * Complex.exp ((c * (a + b) / 2 : ℝ) * I) * sinc (c * (b - a) / 2) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  -- Substitute `u = c x - c (a + b) / 2`, which is symmetric about `0`.
  have hsplit (x : ℝ) : Complex.exp (c * x * I) = Complex.exp ((c * (a + b) / 2 : ℝ) * I) *
      Complex.exp (((c * x - c * (a + b) / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub
      (fun x : ℝ ↦ Complex.exp (x * I)) hc,
    show c * a - c * (a + b) / 2 = -(c * (b - a) / 2) by ring,
    show c * b - c * (a + b) / 2 = c * (b - a) / 2 by ring, integral_exp_mul_I_eq_sinc, real_smul]
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  push_cast
  field_simp

/-- The integral of `x ↦ exp (b i x)` over `[-r, r]` is `2 r sinc (r b)`. -/
theorem integral_exp_mul_mul_I_eq_sinc (b r : ℝ) :
    ∫ x in (-r)..r, Complex.exp (b * x * I) = 2 * r * sinc (r * b) := by
  rw [integral_exp_mul_mul_I_eq_exp_mul_sinc, show b * (r - -r) / 2 = r * b by ring]
  simp [two_mul]

/-- The integral of `x ↦ exp (2 θ i x)` over `[0, 1]` is `exp (θ i) sinc θ`. -/
theorem integral_exp_two_mul_mul_I_eq_exp_mul_sinc (θ : ℝ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * θ * I * x) = Complex.exp (θ * I) * sinc θ := by
  simpa [mul_right_comm] using integral_exp_mul_mul_I_eq_exp_mul_sinc 0 1 (2 * θ)

end Real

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

namespace Complex

open scoped Real

/-- The normalized integral of the complex exponential `exp (i μ x)` over `(-π, π)`. -/
theorem integral_Ioo_cexp_I_mul (μ : ℂ) (hμ : μ ≠ 0) :
    (2 * (π : ℂ))⁻¹ * (∫ x in Set.Ioo (-π) π, cexp (I * μ * x)) =
      sin (π * μ) / (π * μ) := by
  have hI : I * μ ≠ 0 := mul_ne_zero I_ne_zero hμ
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_exp_mul_complex hI]
  have e1 : cexp (I * μ * π) = cexp (π * μ * I) := by ring_nf
  have e2 : cexp (I * μ * (-π : ℝ)) = cexp (-(π * μ) * I) := by push_cast; ring_nf
  rw [e1, e2]
  have he : (cexp (π * μ * I) - cexp (-(π * μ) * I)) / (I * μ) =
      (2 * sin (π * μ)) / μ := by
    rw [div_eq_div_iff hI hμ]
    linear_combination (-I * μ) * two_sin (π * μ) +
      ((cexp (π * μ * I) - cexp (-(π * μ) * I)) * μ) * I_sq
  rw [he]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end Complex
