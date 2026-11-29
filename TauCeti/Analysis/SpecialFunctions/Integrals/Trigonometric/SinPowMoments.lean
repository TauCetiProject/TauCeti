/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection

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
* `Complex.hasSum_integral_sin_pow_mul`: termwise integration over `[0, π]` of a series in powers
  of `sin θ` against an integrable function.

## Implementation notes

Two integrations by parts give
`((n + 2)² - ν²) ∫₀^π sinⁿ⁺²θ g(θ) dθ = (n + 2)(n + 1) ∫₀^π sinⁿθ g(θ) dθ` for every solution of
`g'' = -ν² g`, here `g(θ) = e^{iνθ}`, and the closed form satisfies the same recurrence. Off the
integers the factor `(n + 2)² - ν²` is nonzero, so the moments follow by induction from the cases
`n = 0, 1`; both sides are continuous in `ν`, and the integers have dense complement, so the
identity holds for all `ν`. The moments of `cos νθ` and `sin νθ` are the even and odd parts in
`ν`, since the closed form without `e^{iπν/2}` is even in `ν`.

The proofs are adapted from `integral_sinPow_mul_cos`, `integral_sinPow_mul_sin` and
`hasSum_integral_sinPow` in `DLMF/Struve/AngerWeber/IntegralAndSeries.lean` of B. Braams'
lean-DLMF (Apache-2.0), where the cosine and sine moments are proved separately; the termwise
integration is generalized from continuous to integrable `g`, with the absolute summability of the
coefficients derived instead of assumed.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Nat Real

namespace Complex

/-- The closed form of the sine-power moments without the trigonometric factor,
`π n! / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`. -/
private def sinPowMomentFactor (ν : ℂ) (n : ℕ) : ℂ :=
  π * n ! / 2 ^ n * ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹)

private theorem continuous_sinPowMomentFactor (n : ℕ) :
    Continuous fun ν => sinPowMomentFactor ν n := by
  have hG := differentiable_one_div_Gamma.continuous
  unfold sinPowMomentFactor
  exact continuous_const.mul ((hG.comp (by fun_prop)).mul (hG.comp (by fun_prop)))

/-- The closed form satisfies the moment recurrence. -/
private theorem sinPowMomentFactor_add_two (ν : ℂ) (m : ℕ) :
    (((m : ℂ) + 2) ^ 2 - ν ^ 2) * sinPowMomentFactor ν (m + 2) =
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * sinPowMomentFactor ν m := by
  have hA := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 + (m + ν) / 2)
  have hB := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 + (m - ν) / 2)
  have eA : 1 + (((m + 2 : ℕ) : ℂ) + ν) / 2 = 1 + (m + ν) / 2 + 1 := by push_cast; ring
  have eB : 1 + (((m + 2 : ℕ) : ℂ) - ν) / 2 = 1 + (m - ν) / 2 + 1 := by push_cast; ring
  have hf : ((m + 2)! : ℂ) = (m + 2) * (m + 1) * m ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [sinPowMomentFactor, sinPowMomentFactor, eA, eB, hA, hB, hf]
  ring

/-- The closed form at `n = 0`: `ν π / (Γ(1 + ν/2) Γ(1 - ν/2)) = 2 sin(πν/2)`. -/
private theorem mul_sinPowMomentFactor_zero (ν : ℂ) :
    ν * sinPowMomentFactor ν 0 = 2 * sin (π * ν / 2) := by
  have h := mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (ν / 2)
  have e₁ : 1 + (((0 : ℕ) : ℂ) + ν) / 2 = 1 + ν / 2 := by push_cast; ring
  have e₂ : 1 + (((0 : ℕ) : ℂ) - ν) / 2 = 1 - ν / 2 := by push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [sinPowMomentFactor, e₁, e₂, mul_div_assoc (π : ℂ) ν]
  linear_combination (norm := (field_simp; ring)) (2 * π) * h

/-- The closed form at `n = 1`: `(1 - ν²) π / (2 Γ(1 + (1 + ν)/2) Γ(1 + (1 - ν)/2)) =
2 cos(πν/2)`. -/
private theorem one_sub_sq_mul_sinPowMomentFactor_one (ν : ℂ) :
    (1 - ν ^ 2) * sinPowMomentFactor ν 1 = 2 * cos (π * ν / 2) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub ((1 + ν) / 2)
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((1 + ν) / 2),
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - (1 + ν) / 2)] at h
  have hs : sin (π * ((1 + ν) / 2)) = cos (π * ν / 2) := by
    rw [show (π : ℂ) * ((1 + ν) / 2) = π * ν / 2 + π / 2 by ring, sin_add_pi_div_two]
  have e₁ : 1 + (((1 : ℕ) : ℂ) + ν) / 2 = (1 + ν) / 2 + 1 := by push_cast; ring
  have e₂ : 1 + (((1 : ℕ) : ℂ) - ν) / 2 = 1 - (1 + ν) / 2 + 1 := by push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [sinPowMomentFactor, e₁, e₂, ← hs]
  linear_combination (norm := (field_simp; ring)) (2 * π) * h

/-- Two integrations by parts: for a solution of `g'' = -ν² g`,
`((m + 2)² - ν²) ∫₀^π sinᵐ⁺²θ g(θ) dθ = (m + 2)(m + 1) ∫₀^π sinᵐθ g(θ) dθ`. -/
private theorem integral_sin_pow_add_two_mul {ν : ℂ} {g g₁ : ℝ → ℂ}
    (hg : ∀ θ, HasDerivAt g (g₁ θ) θ) (hg₁ : ∀ θ, HasDerivAt g₁ (-ν ^ 2 * g θ) θ) (m : ℕ) :
    (((m : ℂ) + 2) ^ 2 - ν ^ 2) * ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ (m + 2) * g θ =
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ m * g θ := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ => (hg θ).continuousAt
  -- The boundary term `sinᵐ⁺²θ g₁(θ) - (m + 2) sinᵐ⁺¹θ cos θ g(θ)` vanishes at `0` and `π`.
  have hd : ∀ θ, HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) ^ (m + 2) * g₁ θ -
      ((m : ℂ) + 2) * (Real.sin θ : ℂ) ^ (m + 1) * (Real.cos θ : ℂ) * g θ)
      ((((m : ℂ) + 2) ^ 2 - ν ^ 2) * ((Real.sin θ : ℂ) ^ (m + 2) * g θ) -
        ((m : ℂ) + 2) * ((m : ℂ) + 1) * ((Real.sin θ : ℂ) ^ m * g θ)) θ := by
    intro θ
    have hs := (Real.hasDerivAt_sin θ).ofReal_comp
    have hc := (Real.hasDerivAt_cos θ).ofReal_comp
    convert ((hs.pow (m + 2)).mul (hg₁ θ)).sub
      ((((hs.pow (m + 1)).const_mul ((m : ℂ) + 2)).mul hc).mul (hg θ)) using 1
    have hpy : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    simp only [Pi.mul_apply, Pi.pow_apply, ofReal_neg, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
    linear_combination ((m : ℂ) + 2) * ((m : ℂ) + 1) * (Real.sin θ : ℂ) ^ m * g θ * hpy
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous fun θ : ℝ =>
      (((m : ℂ) + 2) ^ 2 - ν ^ 2) * ((Real.sin θ : ℂ) ^ (m + 2) * g θ) -
        ((m : ℂ) + 2) * ((m : ℂ) + 1) * ((Real.sin θ : ℂ) ^ m * g θ)).intervalIntegrable 0 π)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun θ : ℝ =>
      (((m : ℂ) + 2) ^ 2 - ν ^ 2) * ((Real.sin θ : ℂ) ^ (m + 2) * g θ)).intervalIntegrable 0 π)
    ((by fun_prop : Continuous fun θ : ℝ =>
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * ((Real.sin θ : ℂ) ^ m * g θ)).intervalIntegrable 0 π),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  simp only [Real.sin_pi, Real.sin_zero, ofReal_zero, ne_eq, add_eq_zero, OfNat.ofNat_ne_zero,
    and_false, not_false_eq_true, zero_pow, zero_mul] at hint
  linear_combination hint

/-- The zeroth moment: `-ν² ∫₀^π g(θ) dθ = g₁(π) - g₁(0)` for `g'' = -ν² g`. -/
private theorem neg_sq_mul_integral {ν : ℂ} {g g₁ : ℝ → ℂ} (hg : ∀ θ, HasDerivAt g (g₁ θ) θ)
    (hg₁ : ∀ θ, HasDerivAt g₁ (-ν ^ 2 * g θ) θ) :
    -ν ^ 2 * ∫ θ in (0 : ℝ)..π, g θ = g₁ π - g₁ 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ => (hg θ).continuousAt
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg₁ θ)
    ((by fun_prop : Continuous fun θ : ℝ => -ν ^ 2 * g θ).intervalIntegrable 0 π)

/-- The first moment: `(1 - ν²) ∫₀^π sin θ g(θ) dθ = g(π) + g(0)` for `g'' = -ν² g`. -/
private theorem one_sub_sq_mul_integral_sin_mul {ν : ℂ} {g g₁ : ℝ → ℂ}
    (hg : ∀ θ, HasDerivAt g (g₁ θ) θ) (hg₁ : ∀ θ, HasDerivAt g₁ (-ν ^ 2 * g θ) θ) :
    (1 - ν ^ 2) * ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) * g θ = g π + g 0 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ => (hg θ).continuousAt
  have hd : ∀ θ, HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) * g₁ θ - (Real.cos θ : ℂ) * g θ)
      ((1 - ν ^ 2) * ((Real.sin θ : ℂ) * g θ)) θ := by
    intro θ
    convert ((Real.hasDerivAt_sin θ).ofReal_comp.mul (hg₁ θ)).sub
      ((Real.hasDerivAt_cos θ).ofReal_comp.mul (hg θ)) using 1
    simp only [ofReal_neg]
    ring
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hd θ) ((by fun_prop : Continuous fun θ : ℝ =>
      (1 - ν ^ 2) * ((Real.sin θ : ℂ) * g θ)).intervalIntegrable 0 π)]
  simp

/-- At `θ`, the function `t ↦ e^{ict}` has derivative `ic e^{icθ}`. -/
private theorem hasDerivAt_exp_mul_ofReal_mul_I (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => exp (c * t * I)) (c * I * exp (c * θ * I)) θ :=
  ((((hasDerivAt_id' (θ : ℂ)).const_mul c).mul_const I).cexp.comp_ofReal).congr_deriv (by ring)

/-- Continuous functions of the order that agree off the integers agree everywhere. -/
private theorem eq_of_forall_ne_intCast {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ ν : ℂ, (∀ n : ℤ, ν ≠ n) → f ν = g ν) (ν : ℂ) : f ν = g ν :=
  congrFun (hf.ext_on ((countable_range ((↑) : ℤ → ℂ)).dense_compl ℂ) hg
    fun μ hμ => h μ fun n hn => hμ ⟨n, hn.symm⟩) ν

/-- Off the integers, `k² - ν² ≠ 0` for every natural `k`. -/
private theorem sq_sub_sq_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, ν ≠ m) (k : ℕ) :
    (k : ℂ) ^ 2 - ν ^ 2 ≠ 0 := fun h => by
  rcases mul_eq_zero.1 (show ((k : ℂ) - ν) * (k + ν) = 0 by linear_combination h) with h | h
  · exact hν k (by push_cast; linear_combination -h)
  · exact hν (-k) (by push_cast; linear_combination h)

/-- The sine-power moments of `e^{iνθ}`: for every complex `ν` and natural `n`,
`∫₀^π sinⁿθ e^{iνθ} dθ = π n! e^{iπν/2} / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where `(n ± ν)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_exp_mul_I (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * exp (ν * θ * I) =
      π * n ! / 2 ^ n * exp (π * ν / 2 * I) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  -- Off the integers, induction on `n` in steps of two from the cases `n = 0, 1`.
  have key (ν : ℂ) (hν : ∀ m : ℤ, ν ≠ m) (n : ℕ) :
      ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * exp (ν * θ * I) =
        exp (π * ν / 2 * I) * sinPowMomentFactor ν n := by
    have hg := hasDerivAt_exp_mul_ofReal_mul_I ν
    have hg₁ (θ : ℝ) : HasDerivAt (fun t : ℝ => ν * I * exp (ν * t * I))
        (-ν ^ 2 * exp (ν * θ * I)) θ :=
      ((hg θ).const_mul (ν * I)).congr_deriv (by linear_combination ν ^ 2 * exp (ν * θ * I) * I_sq)
    have hee : exp (π * ν / 2 * I) * exp (π * ν / 2 * I) = exp (ν * π * I) := by
      rw [← exp_add]; ring_nf
    have hee' : exp (π * ν / 2 * I) * exp (-(π * ν / 2) * I) = 1 := by
      rw [← exp_add, ← add_mul, add_neg_cancel, zero_mul, exp_zero]
    induction n using Nat.twoStepInduction with
    | zero =>
      have h := neg_sq_mul_integral hg hg₁
      simp only [pow_zero, one_mul, ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one] at h ⊢
      apply mul_left_cancel₀ (by simpa using sq_sub_sq_ne_zero hν 0 : -ν ^ 2 ≠ 0)
      linear_combination h + (ν * exp (π * ν / 2 * I)) * mul_sinPowMomentFactor_zero ν +
        (ν * exp (π * ν / 2 * I)) * two_sin (π * ν / 2) + ν * I * hee' - ν * I * hee
    | one =>
      have h := one_sub_sq_mul_integral_sin_mul hg hg₁
      simp only [pow_one, ofReal_zero, mul_zero, zero_mul, exp_zero] at h ⊢
      apply mul_left_cancel₀ (by simpa using sq_sub_sq_ne_zero hν 1 : 1 - ν ^ 2 ≠ 0)
      linear_combination h - exp (π * ν / 2 * I) * one_sub_sq_mul_sinPowMomentFactor_one ν -
        exp (π * ν / 2 * I) * two_cos (π * ν / 2) - hee - hee'
    | more m ih _ =>
      apply mul_left_cancel₀ (by simpa using sq_sub_sq_ne_zero hν (m + 2) :
        ((m : ℂ) + 2) ^ 2 - ν ^ 2 ≠ 0)
      rw [integral_sin_pow_add_two_mul hg hg₁ m, ih]
      linear_combination -exp (π * ν / 2 * I) * sinPowMomentFactor_add_two ν m
  -- Both sides are continuous in `ν`, and the integers have dense complement.
  have h := eq_of_forall_ne_intCast
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)
    ((by fun_prop : Continuous fun ν : ℂ => exp (π * ν / 2 * I)).mul
      (continuous_sinPowMomentFactor n)) (fun ν hν => key ν hν n) ν
  simp only [Pi.mul_apply, sinPowMomentFactor] at h
  rw [h]
  ring

/-- The sine-power moments of `cos νθ`: for every complex `ν` and natural `n`,
`∫₀^π sinⁿθ cos νθ dθ = π n! cos(πν/2) / (2ⁿ Γ(1 + (n + ν)/2) Γ(1 + (n - ν)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where `(n ± ν)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_cos_mul (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * cos (ν * θ) =
      π * n ! / 2 ^ n * cos (π * ν / 2) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  have hneg := integral_sin_pow_mul_exp_mul_I (-ν) n
  rw [show (n : ℂ) + -ν = n - ν by ring, show (n : ℂ) - -ν = n + ν by ring,
    show (π : ℂ) * -ν / 2 * I = -(π * ν / 2) * I by ring] at hneg
  have hc (θ : ℝ) : (Real.sin θ : ℂ) ^ n * cos (ν * θ) = 2⁻¹ * ((Real.sin θ : ℂ) ^ n *
      exp (ν * θ * I) + (Real.sin θ : ℂ) ^ n * exp (-ν * θ * I)) := by
    rw [neg_mul ν]
    linear_combination (2⁻¹ * (Real.sin θ : ℂ) ^ n) * two_cos (ν * θ)
  rw [intervalIntegral.integral_congr fun θ _ => hc θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sin_pow_mul_exp_mul_I, hneg]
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
  have hneg := integral_sin_pow_mul_exp_mul_I (-ν) n
  rw [show (n : ℂ) + -ν = n - ν by ring, show (n : ℂ) - -ν = n + ν by ring,
    show (π : ℂ) * -ν / 2 * I = -(π * ν / 2) * I by ring] at hneg
  have hs (θ : ℝ) : (Real.sin θ : ℂ) ^ n * sin (ν * θ) = 2⁻¹ * I * ((Real.sin θ : ℂ) ^ n *
      exp (-ν * θ * I) - (Real.sin θ : ℂ) ^ n * exp (ν * θ * I)) := by
    rw [neg_mul ν]
    linear_combination (2⁻¹ * (Real.sin θ : ℂ) ^ n) * two_sin (ν * θ)
  rw [intervalIntegral.integral_congr fun θ _ => hs θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hneg, integral_sin_pow_mul_exp_mul_I]
  linear_combination -(π * n ! / 2 ^ n / 2 *
    ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹)) * two_sin (π * ν / 2)

/-- Termwise integration over `[0, π]` of a series in powers of `sin θ` against an integrable
function `g`: if `f(θ) = ∑ₖ cₖ sin^{pₖ} θ` for every `θ`, then
`∫₀^π g f = ∑ₖ cₖ ∫₀^π sin^{pₖ} θ g(θ) dθ`. The series converges unconditionally at `θ = π/2`,
where it is `∑ₖ cₖ`, so the coefficients are absolutely summable and dominate the series. -/
theorem hasSum_integral_sin_pow_mul {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    {c : ℕ → ℂ} (p : ℕ → ℕ) {f : ℝ → ℂ}
    (hf : ∀ θ : ℝ, HasSum (fun k => c k * (Real.sin θ : ℂ) ^ p k) (f θ)) :
    HasSum (fun k => c k * ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ p k * g θ)
      (∫ θ in (0 : ℝ)..π, g θ * f θ) := by
  have hc : Summable fun k => ‖c k‖ :=
    summable_norm_iff.2 ((hf (π / 2)).summable.congr fun k => by simp)
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k θ => ‖c k‖ * ‖g θ‖)
    (fun k => ?_) (fun k => Filter.Eventually.of_forall fun θ _ => ?_)
    (Filter.Eventually.of_forall fun θ _ => hc.mul_right _) ?_
    (Filter.Eventually.of_forall fun θ _ => ((hf θ).mul_left (g θ)).congr_fun fun k => by ring)
  · exact (((hg.continuousOn_mul (by fun_prop : ContinuousOn
      (fun θ : ℝ => (Real.sin θ : ℂ) ^ p k) (uIcc 0 π))).const_mul (c k)).def').1
  · rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    gcongr
    calc |Real.sin θ| ^ p k * ‖g θ‖ ≤ 1 * ‖g θ‖ := by
          gcongr
          exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      _ = ‖g θ‖ := one_mul _
  · simp_rw [tsum_mul_right]
    exact hg.norm.const_mul _

end Complex
