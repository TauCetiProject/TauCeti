/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Bessel.J
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.SinPowMoments
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries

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
* `Complex.hasSum_weberE`: the combined power series at every complex order and argument.
* `Complex.hasDerivAt_weberE_order_zero`: the order derivative at zero (DLMF 11.10.28).
* `Complex.angerJ_intCast`: `𝐉_n(z) = J_n(z)` for `n ∈ ℤ` (DLMF 11.10.29), with the forms
  `Complex.angerJ_natCast`, `Complex.angerJ_ofNat`, `Complex.angerJ_zero_left` and
  `Complex.angerJ_one_left` for natural, numeral, zero and unit orders.

## Implementation notes

The series come from expanding `cos(z sin θ)` and `sin(z sin θ)` in powers of `sin θ` and
integrating termwise against `cos νθ` and `sin νθ`, with the sine-power moments of
`TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.SinPowMoments` and the series
`Complex.hasSum_regularizedHGFun_one_pair`. The integer order follows from Bessel's integral
`∫₀^{2π} e^{i(nθ − z sin θ)} dθ = 2π J_n(z)` (`Complex.integral_exp_mul_sub_mul_sin_mul_I`) and the
full-period integral DLMF 11.10.3.

The series are adapted from `angerJ_series`, `weberE_series`, `integral_mul_cos_mul_sin` and
`integral_mul_sin_mul_sin` in `DLMF/Struve/AngerWeber/IntegralAndSeries.lean` of B. Braams'
lean-DLMF (Apache-2.0). The combined Weber series interleaves these series. The order-zero
derivative follows the statement `weberE_order_deriv_zero` in the companion
`DLMF/Struve/AngerWeber/LommelConnections.lean`; its proof here differentiates
`Complex.weberE_neg`.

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

/-- `∫₀^π g(θ) cos(z sin θ) dθ = π T 𝐅₁₂(1 + ν/2, 1 − ν/2; −z²/4)` when the even sine-power
moments of `g` are `T` times those of `cos νθ` without the factor `cos(πν/2)`. -/
private theorem integral_mul_cos_mul_sin {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    {ν T : ℂ}
    (hmom : ∀ k : ℕ, ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ (2 * k) * g θ =
      π * (2 * k)! / 2 ^ (2 * k) * T *
        ((Gamma (1 + ((2 * k : ℕ) + ν) / 2))⁻¹ * (Gamma (1 + ((2 * k : ℕ) - ν) / 2))⁻¹))
    (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, g θ * cos (z * Real.sin θ) =
      π * T * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) := by
  have hS := hg.hasSum_integral_pow_mul Real.continuous_sin.continuousOn
    (c := fun k => (-1) ^ k * z ^ (2 * k) / ((2 * k)! : ℂ)) (fun k => 2 * k)
    fun θ _ => (hasSum_cos (z * Real.sin θ)).congr_fun fun k => by ring
  simp_rw [hmom] at hS
  refine hS.unique (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left (π * T)).congr_fun
    fun k => ?_)
  have hf : (((2 * k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- The Gamma arguments of the moments, in the form `k + b` of the hypergeometric series.
  have e₁ : 1 + (((2 * k : ℕ) : ℂ) + ν) / 2 = k + (1 + ν / 2) := by push_cast; ring
  have e₂ : 1 + (((2 * k : ℕ) : ℂ) - ν) / 2 = k + (1 - ν / 2) := by push_cast; ring
  rw [e₁, e₂, div_pow]
  field_simp

/-- `∫₀^π g(θ) sin(z sin θ) dθ = π T (z/2) 𝐅₁₂(3/2 + ν/2, 3/2 − ν/2; −z²/4)` when the odd
sine-power moments of `g` are `T` times those of `cos νθ` without the factor `cos(πν/2)`. -/
private theorem integral_mul_sin_mul_sin {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    {ν T : ℂ}
    (hmom : ∀ k : ℕ, ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ (2 * k + 1) * g θ =
      π * (2 * k + 1)! / 2 ^ (2 * k + 1) * T *
        ((Gamma (1 + ((2 * k + 1 : ℕ) + ν) / 2))⁻¹ * (Gamma (1 + ((2 * k + 1 : ℕ) - ν) / 2))⁻¹))
    (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, g θ * sin (z * Real.sin θ) =
      π * T * (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have hS := hg.hasSum_integral_pow_mul Real.continuous_sin.continuousOn
    (c := fun k => (-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) (fun k => 2 * k + 1)
    fun θ _ => (hasSum_sin (z * Real.sin θ)).congr_fun fun k => by ring
  simp_rw [hmom] at hS
  refine hS.unique (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left (z / 2)).mul_left
    (π * T) |>.congr_fun fun k => ?_)
  have hf : (((2 * k + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- The Gamma arguments of the moments, in the form `k + b` of the hypergeometric series.
  have e₁ : 1 + (((2 * k + 1 : ℕ) : ℂ) + ν) / 2 = k + (3 / 2 + ν / 2) := by push_cast; ring
  have e₂ : 1 + (((2 * k + 1 : ℕ) : ℂ) - ν) / 2 = k + (3 / 2 - ν / 2) := by push_cast; ring
  rw [e₁, e₂, div_pow]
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
    (fun k => integral_sin_pow_mul_cos_mul ν (2 * k)) z
  have h₂ := integral_mul_sin_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k => integral_sin_pow_mul_sin_mul ν (2 * k + 1)) z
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
    (fun k => integral_sin_pow_mul_sin_mul ν (2 * k)) z
  have h₂ := integral_mul_sin_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k => integral_sin_pow_mul_cos_mul ν (2 * k + 1)) z
  have hsplit : ∫ θ in (0 : ℝ)..π, sin (ν * θ - z * Real.sin θ) =
      (∫ θ in (0 : ℝ)..π, sin (ν * θ) * cos (z * Real.sin θ)) -
        ∫ θ in (0 : ℝ)..π, cos (ν * θ) * sin (z * Real.sin θ) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun θ _ => sin_sub _ _
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberE_def, hsplit, h₁, h₂]
  field_simp

/-- At an integer order the Anger function is the Bessel function (DLMF 11.10.29):
`𝐉_n(z) = J_n(z)` for every `n ∈ ℤ` and every complex `z`. -/
@[simp]
theorem angerJ_intCast (n : ℤ) (z : ℂ) : angerJ n z = besselJ n z := by
  -- `2 cos ψ = e^{iψ} + e^{−iψ}` with `ψ(θ) = nθ − z sin θ`, and `−ψ` is the phase at `(−n, −z)`.
  have hc (θ : ℝ) : cos (n * θ - z * Real.sin θ) = 2⁻¹ * (exp ((n * θ - z * Real.sin θ) * I) +
      exp ((((-n : ℤ) : ℂ) * θ - -z * Real.sin θ) * I)) := by
    have hψ : ((-n : ℤ) : ℂ) * θ - -z * Real.sin θ = -(n * θ - z * Real.sin θ) := by
      push_cast; ring
    rw [hψ, ← two_cos]
    ring
  have hcos : ∫ θ in (0 : ℝ)..2 * π, cos (n * θ - z * Real.sin θ) = 2 * π * besselJ n z := by
    simp only [hc, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_exp_mul_sub_mul_sin_mul_I,
      integral_exp_mul_sub_mul_sin_mul_I, Int.cast_neg, besselJ_neg_comm, neg_neg]
    ring
  -- DLMF 11.10.3 at an integer order: `cos 2πn = 1` and `sin 2πn = 0`.
  have h3 := integral_zero_two_pi_cos_mul_sub_mul_sin n z
  have ec : (2 * π * n : ℂ) = n * (2 * π) := by ring
  have es : (n * (2 * π) : ℂ) = (2 * n : ℤ) * π := by push_cast; ring
  rw [hcos, ec, cos_int_mul_two_pi, es, sin_int_mul_pi] at h3
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  linear_combination (norm := (field_simp; ring)) -(2 * π : ℂ)⁻¹ * h3

/-- At a natural order the Anger function is the Bessel function: `𝐉_n(z) = J_n(z)`. -/
@[simp]
theorem angerJ_natCast (n : ℕ) (z : ℂ) : angerJ n z = besselJ n z := by
  exact_mod_cast angerJ_intCast n z

/-- At a numeral order the Anger function is the Bessel function: `𝐉_n(z) = J_n(z)`. -/
@[simp]
theorem angerJ_ofNat (n : ℕ) [n.AtLeastTwo] (z : ℂ) :
    angerJ ofNat(n) z = besselJ ofNat(n) z :=
  angerJ_natCast n z

/-- At order zero the Anger function is the Bessel function: `𝐉₀(z) = J₀(z)`. -/
@[simp]
theorem angerJ_zero_left (z : ℂ) : angerJ 0 z = besselJ 0 z := by
  exact_mod_cast angerJ_natCast 0 z

/-- At order one the Anger function is the Bessel function: `𝐉₁(z) = J₁(z)`. -/
@[simp]
theorem angerJ_one_left (z : ℂ) : angerJ 1 z = besselJ 1 z := by
  exact_mod_cast angerJ_natCast 1 z

/-- The combined power series of the Weber function: for all complex `ν` and `z`,
`𝐄_ν(z) = ∑_j sin(π(ν - j)/2) (z/2)^j / (Γ(1 + (j + ν)/2) Γ(1 + (j - ν)/2))`. -/
theorem hasSum_weberE (ν z : ℂ) :
    HasSum (fun j : ℕ => sin (π * (ν - j) / 2) * (z / 2) ^ j /
      (Gamma (1 + (j + ν) / 2) * Gamma (1 + (j - ν) / 2))) (weberE ν z) := by
  rw [weberE_eq_regularizedHGFun, sub_eq_add_neg]
  refine HasSum.even_add_odd (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left
    (sin (π * ν / 2))).congr_fun fun k => ?_) ((((hasSum_regularizedHGFun_one_pair _ _ z).mul_left
      (z / 2)).mul_left (cos (π * ν / 2))).neg.congr_fun fun k => ?_)
  · -- The sine argument must be a shift by `kπ` for `sin_antiperiodic.sub_nat_mul_eq`.
    have harg : π * (ν - ((2 * k : ℕ) : ℂ)) / 2 = π * ν / 2 - k * π := by push_cast; ring
    have hΓ₁ : 1 + (((2 * k : ℕ) : ℂ) + ν) / 2 = k + (1 + ν / 2) := by push_cast; ring
    have hΓ₂ : 1 + (((2 * k : ℕ) : ℂ) - ν) / 2 = k + (1 - ν / 2) := by push_cast; ring
    rw [harg, sin_antiperiodic.sub_nat_mul_eq, hΓ₁, hΓ₂]
    ring
  · -- The additional half-period makes `sin_sub_pi_div_two` produce the cosine term.
    have harg : π * (ν - ((2 * k + 1 : ℕ) : ℂ)) / 2 = π * ν / 2 - π / 2 - k * π := by
      push_cast
      ring
    have hΓ₁ : 1 + (((2 * k + 1 : ℕ) : ℂ) + ν) / 2 = k + (3 / 2 + ν / 2) := by push_cast; ring
    have hΓ₂ : 1 + (((2 * k + 1 : ℕ) : ℂ) - ν) / 2 = k + (3 / 2 - ν / 2) := by push_cast; ring
    rw [harg, sin_antiperiodic.sub_nat_mul_eq, sin_sub_pi_div_two, hΓ₁, hΓ₂]
    ring

/-- The Anger function has a complex derivative in its order at every order and argument. -/
theorem hasDerivAt_angerJ_order (z ν : ℂ) :
    HasDerivAt (fun μ => angerJ μ z) (deriv (fun μ => angerJ μ z) ν) ν :=
  (differentiable_angerJ.comp
    (differentiable_id.prodMk (differentiable_const z)) ν).hasDerivAt

/-- The Weber function has a complex derivative in its order at every order and argument. -/
theorem hasDerivAt_weberE_order (z ν : ℂ) :
    HasDerivAt (fun μ => weberE μ z) (deriv (fun μ => weberE μ z) ν) ν :=
  (differentiable_weberE.comp
    (differentiable_id.prodMk (differentiable_const z)) ν).hasDerivAt

/-- The derivative of the Weber function in the order at `ν = 0` (DLMF 11.10.28):
`∂𝐄_ν(z)/∂ν = (π/2) J₀(z)` at `ν = 0`, for every complex `z`. -/
theorem hasDerivAt_weberE_order_zero (z : ℂ) :
    HasDerivAt (fun ν => weberE ν z) (π / 2 * besselJ 0 z) 0 := by
  have hJ := hasDerivAt_angerJ_order z 0
  have hE := hasDerivAt_weberE_order z 0
  have hπ := (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have hd := (hE.comp_of_eq (h := fun ν : ℂ => -ν) (0 : ℂ)
    (hasDerivAt_id (0 : ℂ)).neg (neg_zero.symm)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ν => (weberE_neg ν z).symm)
  have he := ((hπ.ccos.mul hE).sub (hπ.csin.mul hJ)).unique hd
  simp only [id, mul_zero, cos_zero, sin_zero, neg_zero, zero_mul, one_mul, zero_add,
    add_zero, mul_one, angerJ_zero_left] at he
  convert hE using 1
  linear_combination -he / 2

end Complex
