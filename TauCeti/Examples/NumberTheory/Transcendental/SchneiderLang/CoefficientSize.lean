/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.NumberTheory.Transcendental.SchneiderLang.CoefficientSize

/-!
# Sizes of the Taylor coefficients of the Schneider–Lang auxiliary family: normalizations

Small parameters check that the derivative order enters the exponent of the denominator, that
the bound for the house reduces to the bound for the coefficients at cutoff zero, and that the
factor of Liouville's inequality keeps the power `M ^ M` and the exponent `D - 1`.
-/

open TauCeti.SchneiderLang

/-- The derivative order enters the exponent of the denominator: without it the value would be
`2`. -/
example : auxiliaryDenomExponent 1 1 1 1 1 2 = 4 := by
  simp [auxiliaryDenomExponent_def]

/-- With cutoff zero no denominator is needed, and the bound for the house is the bound for the
coefficients. -/
example (n d₀ d₁ S₁ δ : ℕ) (G N : ℝ) :
    auxiliaryDenomExponent n d₀ d₁ 0 S₁ 0 = 0 ∧
      auxiliaryHouseBound n d₀ d₁ 0 S₁ δ G N 0 = Real.exp N := by
  simp [auxiliaryDenomExponent_def, auxiliaryHouseBound_def]

/-- Without polynomial coordinates, one frequency generator and cutoff one give
`H (0) = 2 δ e ^ N G`, which bounds the house of `δ (p 0 + p 1 ε ^ s)` for `s ≤ 1`. -/
example (δ : ℕ) (G N : ℝ) :
    auxiliaryDenomExponent 1 0 1 1 1 0 = 1 ∧
      auxiliaryHouseBound 1 0 1 1 1 δ G N 0 = 2 * δ * Real.exp N * G := by
  refine ⟨by simp [auxiliaryDenomExponent_def], ?_⟩
  simp only [auxiliaryHouseBound_def, auxiliaryDenomExponent_def]
  norm_num

/-- With all parameters equal to one and `N = 0`, the bound is `H (M) = 4 (M + 2) 2 ^ M`. -/
example (M : ℕ) : auxiliaryHouseBound 1 1 1 1 1 1 1 0 M = 4 * (M + 2) * 2 ^ M := by
  simp only [auxiliaryHouseBound_def, auxiliaryDenomExponent_def]
  norm_num
  ring

/-- Over `ℚ` and in total degree zero, the factor of Liouville's inequality is the denominator
`δ ^ a (0)`. -/
example (n d₀ d₁ T S₁ δ : ℕ) (G N : ℝ) :
    auxiliaryLiouvilleBound n d₀ d₁ T S₁ δ G N 1 0 = (δ : ℝ) ^ (d₀ * T + d₁ * n * T * S₁) := by
  simp [auxiliaryLiouvilleBound_def]

/-- With all parameters equal to one, `N = 0` and a quadratic field, the factor of Liouville's
inequality is `8`, `24` and `256` in total degrees `0`, `1` and `2`: the power `M ^ M` appears
only at `M = 2`, and the exponent `D - 1 = 1` keeps one factor `H (M)`. -/
example :
    auxiliaryLiouvilleBound 1 1 1 1 1 1 1 0 2 0 = 8 ∧
      auxiliaryLiouvilleBound 1 1 1 1 1 1 1 0 2 1 = 24 ∧
        auxiliaryLiouvilleBound 1 1 1 1 1 1 1 0 2 2 = 256 := by
  simp only [auxiliaryLiouvilleBound_def, auxiliaryHouseBound_def, auxiliaryDenomExponent_def]
  norm_num

/-- In total degree two, `M ^ M = 4` bounds `σ!`, which is `1` or `2`. -/
example (σ : Fin 2 → ℕ) (hσ : ∑ v, σ v = 2) : ∏ v, (σ v).factorial ≤ 4 := by
  simpa [hσ] using Nat.prod_factorial_le_sum_pow_sum Finset.univ σ
