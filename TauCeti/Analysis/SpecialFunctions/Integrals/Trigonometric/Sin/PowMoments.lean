/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Cosine

/-!
# Sine-power moments of `e^{iνθ}`, `cos νθ` and `sin νθ` over `[0, π]`

For every complex `ν` and natural `n`,

`∫₀^π sinⁿθ e^{iνθ} dθ = π n! e^{iπν/2} / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,
`∫₀^π sinⁿθ cos νθ dθ = π n! cos(πν/2) / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,
`∫₀^π sinⁿθ sin νθ dθ = π n! sin(πν/2) / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,

with reciprocal Gamma factors, which vanish at the poles. At `ν = 0` the first is Wallis's
integral `∫₀^π sinⁿθ dθ`. These moments turn a power series in `sin θ` into a series with
reciprocal Gamma coefficients; they give, for example, the power series of the Anger and Weber
functions.

## Main results

* `Complex.integral_sin_pow_mul_exp_mul_I`, `Complex.integral_sin_pow_mul_cos_mul`,
  `Complex.integral_sin_pow_mul_sin_mul`: the three moments.

## Implementation notes

The exponential moment follows from DLMF 5.12.6 at `a = n + 1`. Its even and odd parts in
`ν` give the cosine and sine moments since the two reciprocal Gamma factors swap under negation.

The proofs are adapted from `integral_sinPow_mul_cos` and `integral_sinPow_mul_sin` in
`DLMF/Struve/AngerWeber/IntegralAndSeries.lean` of B. Braams'
lean-DLMF (Apache-2.0), where the cosine and sine moments are proved separately.
-/

public section

noncomputable section

open scoped Nat Real

namespace Complex

/-- The sine-power moments of `e^{iνθ}`: for every complex `ν` and natural `n`,
`∫₀^π sinⁿθ e^{iνθ} dθ = π n! e^{iπν/2} / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where `(n ± ν)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_exp_mul_I (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * exp (ν * θ * I) =
      π * n ! / 2 ^ n * exp (π * ν / 2 * I) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  have h := (integral_sin_cpow_mul_exp (a := n + 1)
    (by simp only [add_re, natCast_re, one_re]; positivity) ν).2
  simp only [add_sub_cancel_right, cpow_natCast, Gamma_nat_eq_factorial,
    show (1 : ℂ) - (n + 1) = -n by ring, cpow_neg,
    show ((n : ℂ) + 1 + ν + 1) / 2 = 1 + (n + ν) / 2 by ring,
    show ((n : ℂ) + 1 - ν + 1) / 2 = 1 + (n - ν) / 2 by ring,
    show I * π * ν / 2 = π * ν / 2 * I by ring, mul_assoc I ν, mul_comm I (ν * _)] at h
  rw [h]
  ring

/-- The sine-power moments of `e^{-iνθ}`, the moments of `e^{iνθ}` at the order `-ν`. -/
private theorem integral_sin_pow_mul_exp_neg_mul_I (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * exp (-ν * θ * I) =
      π * n ! / 2 ^ n * exp (-(π * ν / 2) * I) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  rw [integral_sin_pow_mul_exp_mul_I, ← sub_eq_add_neg, sub_neg_eq_add, mul_neg, neg_div,
    mul_comm (Gamma (1 + (n - ν) / 2))⁻¹]

/-- The sine-power moments of `cos νθ`: for every complex `ν` and natural `n`,
`∫₀^π sinⁿθ cos νθ dθ = π n! cos(πν/2) / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where `(n ± ν)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_cos_mul (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * cos (ν * θ) =
      π * n ! / 2 ^ n * cos (π * ν / 2) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  have hc (θ : ℝ) : (Real.sin θ : ℂ) ^ n * cos (ν * θ) = 2⁻¹ * ((Real.sin θ : ℂ) ^ n *
      exp (ν * θ * I) + (Real.sin θ : ℂ) ^ n * exp (-ν * θ * I)) := by
    rw [neg_mul ν]
    linear_combination (2⁻¹ * (Real.sin θ : ℂ) ^ n) * two_cos (ν * θ)
  rw [intervalIntegral.integral_congr fun θ _ => hc θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sin_pow_mul_exp_mul_I,
    integral_sin_pow_mul_exp_neg_mul_I]
  linear_combination -(π * n ! / 2 ^ n / 2 *
    ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹)) * two_cos (π * ν / 2)

/-- The sine-power moments of `sin νθ`: for every complex `ν` and natural `n`,
`∫₀^π sinⁿθ sin νθ dθ = π n! sin(πν/2) / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where `(n ± ν)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_sin_mul (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * sin (ν * θ) =
      π * n ! / 2 ^ n * sin (π * ν / 2) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  have hs (θ : ℝ) : (Real.sin θ : ℂ) ^ n * sin (ν * θ) = 2⁻¹ * I * ((Real.sin θ : ℂ) ^ n *
      exp (-ν * θ * I) - (Real.sin θ : ℂ) ^ n * exp (ν * θ * I)) := by
    rw [neg_mul ν]
    linear_combination (2⁻¹ * (Real.sin θ : ℂ) ^ n) * two_sin (ν * θ)
  rw [intervalIntegral.integral_congr fun θ _ => hs θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sin_pow_mul_exp_neg_mul_I,
    integral_sin_pow_mul_exp_mul_I]
  linear_combination -(π * n ! / 2 ^ n / 2 *
    ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹)) * two_sin (π * ν / 2)

end Complex
