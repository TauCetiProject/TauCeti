/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Bessel.J
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.SinPowMoments
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Power series of the Anger and Weber functions, and the Anger function at integer orders

With the entire series
`S₁(ν, z) = 𝐅₁₂(1 + ν/2, 1 − ν/2; −z²/4) = ∑ₖ (−1)ᵏ (z/2)^{2k} / (Γ(k + 1 + ν/2) Γ(k + 1 − ν/2))`
and
`S₂(ν, z) = (z/2) 𝐅₁₂(3/2 + ν/2, 3/2 − ν/2; −z²/4)
  = ∑ₖ (−1)ᵏ (z/2)^{2k+1} / (Γ(k + 3/2 + ν/2) Γ(k + 3/2 − ν/2))`
(DLMF 11.10.10–11.10.11), where `𝐅₁₂(b₁, b₂; x)` is the regularized hypergeometric function
`Complex.regularizedHGFun {1} {b₁, b₂} x`, the Anger and Weber functions are

`𝐉_ν(z) = cos(πν/2) S₁(ν, z) + sin(πν/2) S₂(ν, z)`,
`𝐄_ν(z) = sin(πν/2) S₁(ν, z) − cos(πν/2) S₂(ν, z)`

for all complex `ν` and `z` (DLMF 11.10.8–11.10.9). At an integer order `n` the Anger function is
the Bessel function: `𝐉_n(z) = J_n(z)` (DLMF 11.10.29).

## Main results

* `Complex.angerJ_eq_regularizedHGFun`, `Complex.weberE_eq_regularizedHGFun`: the series
  DLMF 11.10.8–11.10.11.
* `Complex.angerJ_intCast`: `𝐉_n(z) = J_n(z)` for `n ∈ ℤ` (DLMF 11.10.29).

## Implementation notes

The series come from expanding `cos(z sin θ)` and `sin(z sin θ)` in powers of `sin θ` and
integrating termwise against `cos νθ` and `sin νθ`, with the sine-power moments of
`TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.SinPowMoments`. The integer order follows
from the Hansen–Bessel integral `∫_{−π}^{π} e^{iz cos θ} e^{inθ} dθ = 2π iⁿ J_n(z)`
(`Complex.integral_exp_I_mul_cos_mul_exp`) and the full-period integral DLMF 11.10.3.

The series are adapted from `angerJ_series`, `weberE_series`, `integral_mul_cos_mul_sin` and
`integral_mul_sin_mul_sin` in `DLMF/Struve/AngerWeber/IntegralAndSeries.lean` of B. Braams'
lean-DLMF (Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, §11.10, <https://dlmf.nist.gov/11.10>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §10.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped Nat Real

namespace Complex

/-- The series `∑ₖ (−1)ᵏ (z/2)^{2k} / (Γ(k + b₁) Γ(k + b₂))` of `𝐅₁₂(b₁, b₂; −z²/4)`. -/
private theorem hasSum_regularizedHGFun_one_pair (b₁ b₂ z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k) / (Gamma (k + b₁) * Gamma (k + b₂)))
      (regularizedHGFun {1} {b₁, b₂} (-z ^ 2 / 4)) := by
  refine (hasSum_regularizedHGFun (by simp) (-z ^ 2 / 4)).congr_fun fun k => ?_
  have hf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, ascPochhammer_eval_one]
  rw [show -z ^ 2 / 4 = -1 * (z / 2) ^ 2 by ring, mul_pow, ← pow_mul, add_comm b₁, add_comm b₂]
  field_simp

/-- `∫₀^π g(θ) cos(z sin θ) dθ = π T 𝐅₁₂(1 + ν/2, 1 − ν/2; −z²/4)` when the sine-power moments
of `g` are `T` times those of `cos νθ` without the factor `cos(πν/2)`. -/
private theorem integral_mul_cos_mul_sin {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    {ν T : ℂ}
    (hmom : ∀ n : ℕ, ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * g θ =
      π * n ! / 2 ^ n * T * ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹))
    (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, g θ * cos (z * Real.sin θ) =
      π * T * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) := by
  have hS := hasSum_integral_sin_pow_mul
    (c := fun k => (-1) ^ k * z ^ (2 * k) / ((2 * k)! : ℂ)) hg (fun k => 2 * k)
    fun θ => (hasSum_cos (z * Real.sin θ)).congr_fun fun k => by ring
  simp_rw [hmom] at hS
  refine hS.unique (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left (π * T)).congr_fun
    fun k => ?_)
  have hf : (((2 * k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [show 1 + (((2 * k : ℕ) : ℂ) + ν) / 2 = k + (1 + ν / 2) by push_cast; ring,
    show 1 + (((2 * k : ℕ) : ℂ) - ν) / 2 = k + (1 - ν / 2) by push_cast; ring, div_pow]
  field_simp

/-- `∫₀^π g(θ) sin(z sin θ) dθ = π T (z/2) 𝐅₁₂(3/2 + ν/2, 3/2 − ν/2; −z²/4)` when the sine-power
moments of `g` are `T` times those of `cos νθ` without the factor `cos(πν/2)`. -/
private theorem integral_mul_sin_mul_sin {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    {ν T : ℂ}
    (hmom : ∀ n : ℕ, ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * g θ =
      π * n ! / 2 ^ n * T * ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹))
    (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, g θ * sin (z * Real.sin θ) =
      π * T * (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have hS := hasSum_integral_sin_pow_mul
    (c := fun k => (-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) hg (fun k => 2 * k + 1)
    fun θ => (hasSum_sin (z * Real.sin θ)).congr_fun fun k => by ring
  simp_rw [hmom] at hS
  refine hS.unique (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left (z / 2)).mul_left
    (π * T) |>.congr_fun fun k => ?_)
  have hf : (((2 * k + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [show 1 + (((2 * k + 1 : ℕ) : ℂ) + ν) / 2 = k + (3 / 2 + ν / 2) by push_cast; ring,
    show 1 + (((2 * k + 1 : ℕ) : ℂ) - ν) / 2 = k + (3 / 2 - ν / 2) by push_cast; ring, div_pow]
  field_simp
  ring

/-- The power series of the Anger function (DLMF 11.10.8, 11.10.10–11.10.11): for all complex `ν`
and `z`, `𝐉_ν(z) = cos(πν/2) S₁(ν, z) + sin(πν/2) S₂(ν, z)` with
`S₁(ν, z) = 𝐅₁₂(1 + ν/2, 1 − ν/2; −z²/4)` and
`S₂(ν, z) = (z/2) 𝐅₁₂(3/2 + ν/2, 3/2 − ν/2; −z²/4)`. -/
theorem angerJ_eq_regularizedHGFun (ν z : ℂ) :
    angerJ ν z = cos (π * ν / 2) * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) +
      sin (π * ν / 2) *
        (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have h₁ := integral_mul_cos_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (integral_sin_pow_mul_cos_mul ν) z
  have h₂ := integral_mul_sin_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (integral_sin_pow_mul_sin_mul ν) z
  have hsplit : ∫ θ in (0 : ℝ)..π, cos (ν * θ - z * Real.sin θ) =
      (∫ θ in (0 : ℝ)..π, cos (ν * θ) * cos (z * Real.sin θ)) +
        ∫ θ in (0 : ℝ)..π, sin (ν * θ) * sin (z * Real.sin θ) := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun θ _ => cos_sub _ _
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [angerJ_def, hsplit, h₁, h₂]
  field_simp

/-- The power series of the Weber function (DLMF 11.10.9, 11.10.10–11.10.11): for all complex `ν`
and `z`, `𝐄_ν(z) = sin(πν/2) S₁(ν, z) − cos(πν/2) S₂(ν, z)` with
`S₁(ν, z) = 𝐅₁₂(1 + ν/2, 1 − ν/2; −z²/4)` and
`S₂(ν, z) = (z/2) 𝐅₁₂(3/2 + ν/2, 3/2 − ν/2; −z²/4)`. -/
theorem weberE_eq_regularizedHGFun (ν z : ℂ) :
    weberE ν z = sin (π * ν / 2) * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) -
      cos (π * ν / 2) *
        (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have h₁ := integral_mul_cos_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (integral_sin_pow_mul_sin_mul ν) z
  have h₂ := integral_mul_sin_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (integral_sin_pow_mul_cos_mul ν) z
  have hsplit : ∫ θ in (0 : ℝ)..π, sin (ν * θ - z * Real.sin θ) =
      (∫ θ in (0 : ℝ)..π, sin (ν * θ) * cos (z * Real.sin θ)) -
        ∫ θ in (0 : ℝ)..π, cos (ν * θ) * sin (z * Real.sin θ) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun θ _ => sin_sub _ _
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberE_def, hsplit, h₁, h₂]
  field_simp

/-- The Hansen–Bessel integral in the phase form `∫₀^{2π} e^{i(nθ − z sin θ)} dθ = 2π J_n(z)`, for
`n ∈ ℤ`, from `∫_{−π}^{π} e^{iz cos θ} e^{inθ} dθ = 2π iⁿ J_n(z)` by the shift `θ ↦ θ + π/2`. -/
private theorem integral_exp_mul_sub_mul_sin_mul_I (n : ℤ) (z : ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, exp ((n * θ - z * Real.sin θ) * I) = 2 * π * besselJ n z := by
  have hper : Function.Periodic (fun θ : ℝ => exp ((n * θ - z * Real.sin θ) * I)) (2 * π) :=
    fun θ => by
      have h : ((n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) - z * Real.sin (θ + 2 * π)) * I =
          (n * θ - z * Real.sin θ) * I + n * (2 * π * I) := by
        rw [Real.sin_add_two_pi]
        push_cast
        ring
      simp only [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hshift (θ : ℝ) : exp (I * z * Real.cos (θ + π / 2)) * exp (n * ((θ + π / 2 : ℝ)) * I) =
      I ^ n * exp ((n * θ - z * Real.sin θ) * I) := by
    have hI : exp (n * ((π / 2 : ℝ) : ℂ) * I) = I ^ n := by
      rw [mul_assoc, exp_intCast_mul, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
    rw [Real.cos_add_pi_div_two, ← hI, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have h := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ => exp (I * z * Real.cos θ) * exp (n * θ * I)) (π / 2) (a := -(3 * π / 2))
    (b := π / 2)
  rw [show -(3 * π / 2) + π / 2 = -π by ring, show π / 2 + π / 2 = π by ring,
    integral_exp_I_mul_cos_mul_exp] at h
  simp only [hshift, intervalIntegral.integral_const_mul] at h
  have hp := hper.intervalIntegral_add_eq 0 (-(3 * π / 2))
  rw [zero_add, show -(3 * π / 2) + 2 * π = π / 2 by ring] at hp
  rw [hp]
  exact mul_left_cancel₀ (zpow_ne_zero n I_ne_zero) (by rw [h]; ring)

/-- At an integer order the Anger function is the Bessel function (DLMF 11.10.29):
`𝐉_n(z) = J_n(z)` for every `n ∈ ℤ` and every complex `z`. -/
theorem angerJ_intCast (n : ℤ) (z : ℂ) : angerJ n z = besselJ n z := by
  -- `2 cos ψ = e^{iψ} + e^{−iψ}` with `ψ(θ) = nθ − z sin θ`, and `−ψ` is the phase at `(−n, −z)`.
  have hc (θ : ℝ) : cos (n * θ - z * Real.sin θ) = 2⁻¹ * (exp ((n * θ - z * Real.sin θ) * I) +
      exp ((((-n : ℤ) : ℂ) * θ - -z * Real.sin θ) * I)) := by
    rw [show (((-n : ℤ) : ℂ) * θ - -z * Real.sin θ) = -(n * θ - z * Real.sin θ) by push_cast; ring,
      ← two_cos]
    ring
  have hcos : ∫ θ in (0 : ℝ)..2 * π, cos (n * θ - z * Real.sin θ) = 2 * π * besselJ n z := by
    simp only [hc, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_exp_mul_sub_mul_sin_mul_I,
      integral_exp_mul_sub_mul_sin_mul_I, Int.cast_neg, besselJ_neg_comm, neg_neg]
    ring
  have h3 := integral_zero_two_pi_cos_mul_sub_mul_sin n z
  rw [hcos, show (2 * π * n : ℂ) = n * (2 * π) by ring, cos_int_mul_two_pi,
    show (n * (2 * π) : ℂ) = (2 * n : ℤ) * π by push_cast; ring, sin_int_mul_pi] at h3
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  linear_combination (norm := (field_simp; ring)) -(2 * π : ℂ)⁻¹ * h3

end Complex
