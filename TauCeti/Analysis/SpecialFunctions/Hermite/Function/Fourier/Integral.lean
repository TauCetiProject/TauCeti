/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Analysis.SpecialFunctions.Hermite.FourierIntegral

/-!
# The Hermite functions as Gaussian Fourier integrals on shifted lines

The Gaussian Fourier moment formula of `TauCeti.Analysis.SpecialFunctions.Hermite.FourierIntegral`
holds on every horizontal line of integration
(`TauCeti.integral_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul`). Translated to the Hermite function
`ψₙ` (`TauCeti.hermiteFunction`) in the variable `X = √2 x`, it reads, for every real `b`,

`ψₙ(X/√2) = exp(X²/4 + b²/2 - X b) / (√(2π) √(n! √π)) ∫ (b + i s)ⁿ exp(-s²/2 + i (b - X) s) ds`.

The free height `b` of the line is what saddle-point asymptotics choose, for instance at the
turning point (`TauCeti.tendsto_edgeHermiteFunction_self`).

## Main results

* `TauCeti.hermiteFunction_div_sqrt_two_eq_integral`: the shifted Fourier representation.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial
open scoped Nat Real

namespace TauCeti

/-- **The Hermite function as a shifted Gaussian Fourier integral.** For real `X` and every real
`b`, `ψₙ(X/√2) = exp(X²/4 + b²/2 - X b) / (√(2π) √(n! √π))
∫ (b + i s)ⁿ exp(-s²/2 + i (b - X) s) ds`. Choosing `b` near the saddle point of the integrand
is the starting point of saddle-point asymptotics. -/
theorem hermiteFunction_div_sqrt_two_eq_integral (n : ℕ) (X b : ℝ) :
    (hermiteFunction n (X / √2) : ℂ) =
      (Real.exp (X ^ 2 / 4 + b ^ 2 / 2 - X * b) / (√(2 * π) * √(n ! * √π)) : ℝ) *
        ∫ s : ℝ, ((b : ℂ) + s * I) ^ n * cexp (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I) := by
  have hpt (s : ℝ) : ((s : ℂ) + -(b * I)) ^ n *
      cexp (-((s : ℂ) + -(b * I)) ^ 2 / 2 - I * X * ((s : ℂ) + -(b * I))) =
      (-I) ^ n * cexp (b ^ 2 / 2 - X * b) *
        (((b : ℂ) + s * I) ^ n * cexp (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I)) := by
    have h1 : (s : ℂ) + -(b * I) = -I * (b + s * I) := by linear_combination (s : ℂ) * I_sq
    have h2 : -((s : ℂ) + -(b * I)) ^ 2 / 2 - I * X * ((s : ℂ) + -(b * I)) =
        (b ^ 2 / 2 - X * b) + (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I) := by
      linear_combination ((X : ℂ) * b - b ^ 2 / 2) * I_sq
    rw [h2, h1, mul_pow, Complex.exp_add]
    ring
  have h := integral_add_pow_mul_cexp_neg_sq_div_two_sub_I_mul n (-(b * I)) X
  simp_rw [hpt, integral_const_mul] at h
  have he : cexp (b ^ 2 / 2 - X * b) * cexp (-(b ^ 2 / 2 - X * b)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hint : ∫ s : ℝ, ((b : ℂ) + s * I) ^ n * cexp (-(s : ℂ) ^ 2 / 2 + (b - X) * s * I) =
      (√(2 * π) : ℝ) * aeval (X : ℂ) (hermite n) * cexp (-(X : ℂ) ^ 2 / 2) *
        cexp (-(b ^ 2 / 2 - X * b)) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (neg_ne_zero.2 I_ne_zero))
      (Complex.exp_ne_zero (b ^ 2 / 2 - X * b)))
    linear_combination h - ((√(2 * π) : ℝ) * (-I) ^ n * aeval (X : ℂ) (hermite n) *
      cexp (-(X : ℂ) ^ 2 / 2)) * he
  have hX : X / √2 * √2 = X := div_mul_cancel₀ X (Real.sqrt_ne_zero'.2 two_pos)
  have hX2 : (X / √2) ^ 2 / 2 = X ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  have hcast : aeval (X : ℂ) (hermite n) = ((aeval X (hermite n) : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply ℂ X (hermite n)
  have hpi : (√(2 * π) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have key : cexp (X ^ 2 / 4 + b ^ 2 / 2 - X * b) * (cexp (-(X : ℂ) ^ 2 / 2) *
      cexp (-(b ^ 2 / 2 - X * b))) = cexp (-(X ^ 2 / 4)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hint, hermiteFunction_def, hX, hX2, hcast]
  push_cast
  rw [← key]
  field_simp

end TauCeti
