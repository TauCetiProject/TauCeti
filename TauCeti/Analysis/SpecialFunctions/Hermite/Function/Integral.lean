/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Wallis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Dilation
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Centre
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Integrals of the Hermite functions

The integral over the line of an odd Hermite function `ψₙ` vanishes. The Hermite functions are
eigenfunctions of the Fourier transform, whose value at the frequency `0` is the integral. Hence
`∫ ψ₂ₖ = (-1)ᵏ √(2π) ψ₂ₖ(0)`, which is positive, and the Wallis identity for `ψ₂ₖ(0)` gives
`Wₖ (2k + 1) (∫ ψ₂ₖ)⁴ = 4 π`, where the partial Wallis products `Wₖ` tend to `π / 2`. It follows
that `(2n)^{1/4} ∫ ψₙ → 2` along the even `n`.

## Main results

* `TauCeti.integral_dilatedHermiteFunction_eq_zero_of_odd`: the integrals of the dilates of the odd
  Hermite functions vanish.
* `TauCeti.integral_hermiteFunction_two_mul`: `∫ ψ₂ₖ = (-1)ᵏ √(2π) ψ₂ₖ(0)`.
* `TauCeti.integral_hermiteFunction_two_mul_pos`,
  `TauCeti.integral_dilatedHermiteFunction_two_mul_pos`: the integrals of the even Hermite functions
  and of their dilates are positive.
* `TauCeti.wallisW_mul_integral_hermiteFunction_pow_four`: the Wallis identity.
* `TauCeti.tendsto_rpow_mul_integral_hermiteFunction`: the asymptotics `(4k)^{1/4} ∫ ψ₂ₖ → 2`.
-/

public section

open Filter MeasureTheory Polynomial Real
open scoped Topology

namespace TauCeti

/-- The integral of an odd dilated Hermite function vanishes. -/
theorem integral_dilatedHermiteFunction_eq_zero_of_odd (c : ℝ) {n : ℕ} (hn : Odd n) :
    ∫ x, dilatedHermiteFunction c n x = 0 :=
  MeasureTheory.integral_eq_zero_of_odd
    (.of_forall fun x ↦ by rw [dilatedHermiteFunction_neg, hn.neg_one_pow, neg_one_mul])

/-- The integral of the derivative of a dilated Hermite function vanishes. -/
theorem integral_deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    ∫ x, deriv (dilatedHermiteFunction c k) x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ (hasDerivAt_dilatedHermiteFunction c k x).differentiableAt.hasDerivAt)
    (integrable_deriv_dilatedHermiteFunction c k) (integrable_dilatedHermiteFunction c k)

/-- **The integral of an even Hermite function in terms of its value at the origin**:
`∫ ψ₂ₖ = (-1)ᵏ √(2π) ψ₂ₖ(0)`, since `ψ₂ₖ` is an eigenfunction of the Fourier transform. -/
theorem integral_hermiteFunction_two_mul (k : ℕ) :
    ∫ x, hermiteFunction (2 * k) x = (-1) ^ k * √(2 * π) * hermiteFunction (2 * k) 0 := by
  have h := congrFun (fourier_twoPiHermiteFunction (2 * k)) 0
  have h2 : 0 < √(2 * π) := by positivity
  rw [fourier_apply_zero, integral_complex_ofReal, pow_mul, neg_sq, Complex.I_sq] at h
  simp only [twoPiHermiteFunction_def, integral_const_mul, mul_zero, Measure.integral_comp_mul_left
    (hermiteFunction (2 * k)), smul_eq_mul, abs_inv, abs_of_pos h2] at h
  norm_cast at h
  push_cast at h
  field_simp at h
  linear_combination h

/-- The integral of an even Hermite function is positive. -/
theorem integral_hermiteFunction_two_mul_pos (k : ℕ) : 0 < ∫ x, hermiteFunction (2 * k) x := by
  have h : aeval (0 : ℝ) (hermite (2 * k)) = (-1) ^ k * ((2 * k - 1).doubleFactorial : ℝ) := by
    simpa [← coeff_zero_eq_aeval_zero'] using congrArg ((↑) : ℤ → ℝ) (coeff_hermite_explicit k 0)
  have hsign : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by simp [← mul_pow]
  have hc : 0 < (-1) ^ k * aeval (0 : ℝ) (hermite (2 * k)) := by
    rw [h, ← mul_assoc, hsign, one_mul]
    exact_mod_cast Nat.doubleFactorial_pos _
  rw [integral_hermiteFunction_two_mul, hermiteFunction_def, zero_mul, mul_div_assoc,
    mul_mul_mul_comm]
  exact mul_pos hc (mul_pos (by positivity) (div_pos (exp_pos _)
    (sqrt_factorial_mul_sqrt_pi_pos _)))

/-- For a scale `c > 0`, the integral of an even dilated Hermite function is positive. -/
theorem integral_dilatedHermiteFunction_two_mul_pos (hc : 0 < c) (m : ℕ) :
    0 < ∫ x, dilatedHermiteFunction c (2 * m) x := by
  simp only [dilatedHermiteFunction_def]
  rw [integral_const_mul, Measure.integral_comp_mul_left (hermiteFunction (2 * m)) c, smul_eq_mul]
  have := integral_hermiteFunction_two_mul_pos m
  positivity

/-- **The Wallis identity for the integrals of the Hermite functions**:
`Wₖ (2k + 1) (∫ ψ₂ₖ)⁴ = 4 π`, where `Wₖ` is the partial Wallis product `Real.Wallis.W k`. -/
theorem wallisW_mul_integral_hermiteFunction_pow_four (k : ℕ) :
    Wallis.W k * (2 * k + 1) * (∫ x, hermiteFunction (2 * k) x) ^ 4 = 4 * π := by
  have h1 : ((-1 : ℝ) ^ k) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : √(2 * π) ^ 4 = 4 * π ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (by positivity)]
    ring
  rw [integral_hermiteFunction_two_mul, mul_pow, mul_pow, h1, h2]
  linear_combination 4 * π * pi_mul_wallisW_mul_hermiteFunction_apply_zero_pow_four k

/-- **The integrals of the even Hermite functions decay like `n^{-1/4}`**:
`(4k)^{1/4} ∫ ψ₂ₖ → 2`. -/
theorem tendsto_rpow_mul_integral_hermiteFunction : Tendsto
    (fun k : ℕ ↦ (4 * k : ℝ) ^ (1 / 4 : ℝ) * ∫ x, hermiteFunction (2 * k) x) atTop (𝓝 2) := by
  have h1 : Tendsto (fun k : ℕ ↦ 8 * π * ((k : ℝ) / (k + 1 / 2)) * (Wallis.W k)⁻¹) atTop
      (𝓝 (8 * π * 1 * (π / 2)⁻¹)) :=
    ((tendsto_natCast_div_add_atTop (1 / 2 : ℝ)).const_mul _).mul
      (Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity))
  have h2 := h1.rpow_const (p := 1 / 4) (.inr (by norm_num))
  have h3 : (8 * π * 1 * (π / 2)⁻¹) ^ (1 / 4 : ℝ) = 2 := by
    rw [show 8 * π * 1 * (π / 2)⁻¹ = 2 ^ (4 : ℕ) by field_simp; norm_num, one_div]
    exact pow_rpow_inv_natCast zero_le_two four_ne_zero
  rw [h3] at h2
  refine h2.congr fun k ↦ ?_
  have hpos := integral_hermiteFunction_two_mul_pos k
  have hW := Wallis.W_pos k
  have h4 : 8 * π * ((k : ℝ) / (k + 1 / 2)) * (Wallis.W k)⁻¹ =
      4 * k * (∫ x, hermiteFunction (2 * k) x) ^ 4 := by
    have h := wallisW_mul_integral_hermiteFunction_pow_four k
    field_simp
    linear_combination (-4 * (k : ℝ)) * h
  rw [h4, mul_rpow (by positivity) (by positivity),
    show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast hpos.le (by norm_num)]

end TauCeti
