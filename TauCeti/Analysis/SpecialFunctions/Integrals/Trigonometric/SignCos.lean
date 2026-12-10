/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.Sign

/-!
# The first Fourier coefficient of the square wave `sgn ∘ cos`

The square wave `φ ↦ sgn (cos (φ - α))` is `1` on the half period around `α` and `-1` on the
other half. Integrating it against `exp (φ i)` over any period gives `4 exp (α i)`
(`TauCeti.integral_sign_cos_sub_mul_exp`): on `[α - π / 2, α + π / 2]` the integral of
`exp (φ i)` is `2 exp (α i)`, and on the complementary half period it is `-2 exp (α i)`.

Averaging the sign pattern of a common phase against `exp (φ i)` this way represents unit complex
numbers by real signs, as in the complex contraction principle for real Rademacher sums.
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The square wave `sgn ∘ cos` against `exp (ψ i)`, on the period `[-π / 2, 3π / 2]` split at the
sign changes of the cosine. -/
private theorem integral_sign_cos_mul_exp :
    ∫ ψ in -(π / 2)..π + π / 2, (Real.sign (Real.cos ψ) : ℂ) * Complex.exp (ψ * Complex.I) = 4 := by
  have hcont : Continuous fun ψ : ℝ ↦ Complex.exp (ψ * Complex.I) := by fun_prop
  have hint (a b : ℝ) : IntervalIntegrable
      (fun ψ : ℝ ↦ (Real.sign (Real.cos ψ) : ℂ) * Complex.exp (ψ * Complex.I)) volume a b := by
    refine (hcont.norm.intervalIntegrable a b).mono_fun' (by fun_prop)
      (Filter.Eventually.of_forall fun ψ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sign_le_one _)
  have hexp (a b : ℝ) : ∫ ψ in a..b, Complex.exp (ψ * Complex.I) =
      (Complex.exp (b * Complex.I) - Complex.exp (a * Complex.I)) / Complex.I := by
    simp_rw [mul_comm _ Complex.I]
    exact integral_exp_mul_complex Complex.I_ne_zero
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (hint _ _) (hint _ _)]
  -- on `(-π/2, π/2)` the cosine is positive; the endpoint `π/2` is null
  have h₁ : ∫ ψ in -(π / 2)..π / 2, (Real.sign (Real.cos ψ) : ℂ) * Complex.exp (ψ * Complex.I) =
      ∫ ψ in -(π / 2)..π / 2, Complex.exp (ψ * Complex.I) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (π / 2)).ae_notMem volume] with ψ hne hψ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hψ
    have hpos := Real.cos_pos_of_mem_Ioo ⟨hψ.1, lt_of_le_of_ne hψ.2 hne⟩
    simp [Real.sign_of_pos hpos]
  -- on `(π/2, 3π/2)` the cosine is negative; the endpoint `3π/2` is null
  have h₂ : ∫ ψ in π / 2..π + π / 2, (Real.sign (Real.cos ψ) : ℂ) * Complex.exp (ψ * Complex.I) =
      ∫ ψ in π / 2..π + π / 2, -Complex.exp (ψ * Complex.I) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (π + π / 2)).ae_notMem volume] with ψ hne hψ
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hψ
    have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hψ.1 (lt_of_le_of_ne hψ.2 hne)
    simp [Real.sign_of_neg hneg]
  rw [h₁, h₂, intervalIntegral.integral_neg, hexp, hexp]
  push_cast
  simp only [add_mul, neg_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  field_simp
  ring

/-- **The first Fourier coefficient of the square wave.** Over every period `[a, a + 2π]`,
`∫ sgn (cos (φ - α)) exp (φ i) dφ = 4 exp (α i)`. -/
theorem integral_sign_cos_sub_mul_exp (a α : ℝ) :
    ∫ φ in a..a + 2 * π, (Real.sign (Real.cos (φ - α)) : ℂ) * Complex.exp (φ * Complex.I) =
      4 * Complex.exp (α * Complex.I) := by
  set g : ℝ → ℂ := fun φ ↦ (Real.sign (Real.cos (φ - α)) : ℂ) * Complex.exp (φ * Complex.I)
    with hg
  have hexp : Function.Periodic (fun φ : ℝ ↦ Complex.exp (φ * Complex.I)) (2 * π) := fun φ ↦ by
    simpa using Complex.exp_mul_I_periodic (φ : ℂ)
  have hper : Function.Periodic g (2 * π) :=
    ((Real.cos_periodic.sub_const α).comp fun x ↦ (Real.sign x : ℂ)).mul hexp
  -- move the period to `[α - π/2, α + 3π/2]`, then translate it by `-α`
  have hshift : ∫ φ in a..a + 2 * π, g φ = ∫ ψ in -(π / 2)..π + π / 2, g (ψ + α) := by
    rw [hper.intervalIntegral_add_eq a (-(π / 2) + α), intervalIntegral.integral_comp_add_right]
    congr 1
    ring
  have hfun (ψ : ℝ) : g (ψ + α) =
      (Real.sign (Real.cos ψ) : ℂ) * Complex.exp (ψ * Complex.I) * Complex.exp (α * Complex.I) := by
    simp only [hg, add_sub_cancel_right, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
  simp_rw [hshift, hfun, intervalIntegral.integral_mul_const, integral_sign_cos_mul_exp]

end TauCeti
