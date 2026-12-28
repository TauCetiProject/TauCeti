/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.DerivativesAtZero
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.HeatEquation
import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# The modular `λ` function as a quotient of theta constants

The modular `λ` function `TauCeti.ModularForm.modularLambda` is defined as the eta quotient
`16 (η(τ/2) η(2τ)² / η(τ)³)⁸`. Classically it is introduced instead through the Jacobi theta
constants, as the square `λ = k²` of the modulus `k = θ₂²(0|τ)/θ₃²(0|τ)`
(`TauCeti.thetaModulus`). This file proves that the two agree on the upper half-plane:

  `λ(τ) = k(τ)² = (θ₂(0|τ)/θ₃(0|τ))⁴`  and  `1 - λ(τ) = k′(τ)² = (θ₄(0|τ)/θ₃(0|τ))⁴`,

with `k′ = θ₄²(0|τ)/θ₃²(0|τ)` the complementary modulus (`TauCeti.thetaComplModulus`). Both
descriptions share the nome `q = e^{π i τ}`. The comparison goes through Jacobi's products for the
theta constants (`TauCeti.jacobiThetaTwo_zero_eq_mul_tprod` and `TauCeti.jacobiTheta_eq_tprod`):
with `Q = q²`,

  `θ₂(0|τ) = 2 q^{1/4} ∏_{n ≥ 1} (1 + Qⁿ)² (1 - Qⁿ)`,
  `θ₃(0|τ) = ∏_{n ≥ 1} (1 + q^{2n-1})² (1 - Qⁿ)`,

so `(θ₂/θ₃)⁴ = 16 q (∏_{n ≥ 1} (1 + q^{2n}) / ∏_{n ≥ 1} (1 + q^{2n-1}))⁸`, which is the product
formula `TauCeti.ModularForm.modularLambda_eq_mul_tprod_div_tprod` for the eta quotient. The
complementary identity then follows from `k² + k′² = 1`, which is Jacobi's quartic identity
`θ₃⁴ = θ₂⁴ + θ₄⁴`.

Read backwards, with Jacobi's product `θ₄(0|τ) = ∏_{n ≥ 1} (1 - q^{2n-1})² (1 - Qⁿ)`
(`TauCeti.jacobiThetaFour_zero_eq_tprod`), the quotient `1 - λ = (θ₄/θ₃)⁴` gives the product formula
`1 - λ = (∏_{n ≥ 0} (1 - q^{2n+1}) / ∏_{n ≥ 0} (1 + q^{2n+1}))⁸`, and with Euler's identity also
`λ (1 - λ) = 16 q / ∏_{n ≥ 0} (1 + q^{2n+1})²⁴`.

## Main results

* `TauCeti.ModularForm.modularLambda_eq_thetaModulus_sq`: `λ = k²`.
* `TauCeti.ModularForm.modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four`:
  `λ = (θ₂/θ₃)⁴`.
* `TauCeti.ModularForm.one_sub_modularLambda_eq_thetaComplModulus_sq`: `1 - λ = k′²`.
* `TauCeti.ModularForm.one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four`:
  `1 - λ = (θ₄/θ₃)⁴`.
* `TauCeti.ModularForm.one_sub_modularLambda_eq_tprod_div_tprod`,
  `TauCeti.ModularForm.modularLambda_mul_one_sub_eq_mul_div_tprod`: the product formulas for `1 - λ`
  and `λ (1 - λ)`.
* `TauCeti.ModularForm.nomeDeriv_modularLambda`: `q dλ/dq = λ θ₄(0|τ)⁴`, using
  the `TauCeti.nomeDeriv` operator from `JacobiTheta/HeatEquation`.
* `TauCeti.ModularForm.nomeDeriv_comp_ofComplex`: the bridge
  `nomeDeriv (F ∘ ofComplex) = 2 D F` to Mathlib's normalized derivative.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§21.61 and 21.7.
* K. Chandrasekharan, *Elliptic Functions*, Chapter VII, §7.
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), (1.0.2).
-/

public section

open Complex
open scoped Real UpperHalfPlane

namespace TauCeti.ModularForm

open Derivative in
/-- The nome derivative is twice Mathlib's normalized derivative on the upper half-plane. -/
theorem nomeDeriv_comp_ofComplex (F : ℍ → ℂ) (z : ℍ) :
    nomeDeriv (F ∘ (_root_.UpperHalfPlane.ofComplex : ℂ → ℍ)) z =
      2 * normalizedDerivOfComplex F z := by
  rw [nomeDeriv_def, normalizedDerivOfComplex]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- **`λ` is the square of the modulus**: on the upper half-plane the eta quotient
`λ(τ) = 16 (η(τ/2) η(2τ)² / η(τ)³)⁸` equals `k(τ)²`, where `k = θ₂²(0|τ)/θ₃²(0|τ)` is the modulus
of the theta functions. -/
theorem modularLambda_eq_thetaModulus_sq {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambda τ = thetaModulus τ ^ 2 := by
  have hE : ∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1)) =
      ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 2)) := tprod_congr fun n ↦ by
    rw [exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq, ← pow_mul, mul_add, mul_one]
  have hq : cexp (π * I * τ / 4) ^ 4 = cexp (π * I * τ) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h₃ := jacobiThetaThree_zero_ne_zero hτ
  rw [modularLambda_eq_mul_tprod_div_tprod hτ, thetaModulus_def,
    jacobiThetaTwo_zero_eq_mul_tprod hτ, hE]
  rw [jacobiThetaThree_zero, jacobiTheta_eq_tprod hτ] at h₃ ⊢
  -- What remains is an identity between the products `P = ∏ (1 + q^{2n})`,
  -- `O = ∏ (1 + q^{2n-1})` and `F = ∏ (1 - Qⁿ)`, with `q` written as `r⁴`.
  generalize ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 2)) = P
  generalize ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1)) = O at h₃ ⊢
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) = F at h₃ ⊢
  rw [← hq]
  generalize cexp (π * I * τ / 4) = r
  have hO : O ≠ 0 := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul h₃)
  have hF : F ≠ 0 := right_ne_zero_of_mul h₃
  field_simp
  ring

/-- **`λ` as a theta quotient**: on the upper half-plane `λ(τ) = (θ₂(0|τ)/θ₃(0|τ))⁴`. -/
theorem modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambda τ = (jacobiThetaTwo 0 τ / jacobiThetaThree 0 τ) ^ 4 := by
  rw [modularLambda_eq_thetaModulus_sq hτ, thetaModulus_def]
  ring

/-- **`1 - λ` is the square of the complementary modulus**: on the upper half-plane
`1 - λ(τ) = k′(τ)²`, where `k′ = θ₄²(0|τ)/θ₃²(0|τ)`. This is `k² + k′² = 1`, Jacobi's quartic
identity `θ₃⁴ = θ₂⁴ + θ₄⁴`. -/
theorem one_sub_modularLambda_eq_thetaComplModulus_sq {τ : ℂ} (hτ : 0 < τ.im) :
    1 - modularLambda τ = thetaComplModulus τ ^ 2 := by
  rw [modularLambda_eq_thetaModulus_sq hτ, ← thetaModulus_sq_add_thetaComplModulus_sq hτ,
    add_sub_cancel_left]

/-- **`1 - λ` as a theta quotient**: on the upper half-plane
`1 - λ(τ) = (θ₄(0|τ)/θ₃(0|τ))⁴`. -/
theorem one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four {τ : ℂ}
    (hτ : 0 < τ.im) :
    1 - modularLambda τ = (jacobiThetaFour 0 τ / jacobiThetaThree 0 τ) ^ 4 := by
  rw [one_sub_modularLambda_eq_thetaComplModulus_sq hτ, thetaComplModulus_def]
  ring

/-! ### Nome derivative -/

/-- **The nome derivative of `λ`**: on the upper half-plane, `q dλ/dq = λ θ₄(0|τ)⁴`. -/
theorem nomeDeriv_modularLambda {τ : ℂ} (hτ : 0 < τ.im) :
    nomeDeriv modularLambda τ = modularLambda τ * jacobiThetaFour 0 τ ^ 4 := by
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have hratio :=
    iteratedDeriv_two_jacobiThetaFour_div_sub_iteratedDeriv_two_jacobiThetaThree_div τ
  rw [div_sub_div _ _ h4 h3, div_eq_iff (mul_ne_zero h4 h3)] at hratio
  simp only [iteratedDeriv_eq_iterate] at hratio
  -- near `τ`, `λ = 1 - (θ₄/θ₃)⁴`; differentiate with the heat equation for `θ₃` and `θ₄`
  have hlocal : HasDerivAt (fun σ ↦ 1 - (jacobiThetaFour 0 σ / jacobiThetaThree 0 σ) ^ 4)
      (π * I * (modularLambda τ * jacobiThetaFour 0 τ ^ 4)) τ := by
    convert (hasDerivAt_const τ (1 : ℂ)).sub (((hasDerivAt_jacobiThetaFour_snd 0 hτ.ne').div
      (hasDerivAt_jacobiThetaThree_snd 0 hτ.ne') h3).pow 4) using 1
    rw [modularLambda_eq_jacobiThetaTwo_div_jacobiThetaThree_pow_four hτ]
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    linear_combination -π * I * jacobiThetaFour 0 τ ^ 3 * hratio
  have heq : modularLambda =ᶠ[nhds τ]
      fun σ ↦ 1 - (jacobiThetaFour 0 σ / jacobiThetaThree 0 σ) ^ 4 := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hτ] with σ hσ
    rw [← one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hσ, sub_sub_cancel]
  rw [(hlocal.congr_of_eventuallyEq heq).nomeDeriv_eq]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-! ### Product formulas for `1 - λ` and `λ (1 - λ)` -/

/-- **The product formula for `1 - λ`**: with `q = e^{π i τ}`,
`1 - λ(τ) = (∏_{n ≥ 0} (1 - q^{2n+1}) / ∏_{n ≥ 0} (1 + q^{2n+1}))⁸` on the upper half-plane. This
is `1 - λ = (θ₄/θ₃)⁴` in terms of Jacobi's products for `θ₃` and `θ₄`. -/
theorem one_sub_modularLambda_eq_tprod_div_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    1 - modularLambda τ = ((∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1))) /
      ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 8 := by
  have h₃ := jacobiThetaThree_zero_ne_zero hτ
  rw [jacobiThetaThree_zero, jacobiTheta_eq_tprod hτ] at h₃
  rw [one_sub_modularLambda_eq_jacobiThetaFour_div_jacobiThetaThree_pow_four hτ,
    jacobiThetaFour_zero_eq_tprod hτ, jacobiThetaThree_zero, jacobiTheta_eq_tprod hτ,
    mul_div_mul_right _ _ (right_ne_zero_of_mul h₃), ← div_pow, ← pow_mul]

/-- **The product formula for `λ (1 - λ)`**: with `q = e^{π i τ}`,
`λ(τ) (1 - λ(τ)) = 16 q / ∏_{n ≥ 0} (1 + q^{2n+1})²⁴` on the upper half-plane. It follows from
the product formulas for `λ` and `1 - λ` by Euler's identity. The integral form of this product,
for the series `x = λ / 16`, is
`TauCeti.ModularForm.modularLambdaCoordinate_mul_one_sub_sixteen_mul`. -/
theorem modularLambda_mul_one_sub_eq_mul_div_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambda τ * (1 - modularLambda τ) =
      16 * cexp (π * I * τ) / (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 24 := by
  -- by Euler's identity the products in the two factors combine to a power of `∏ (1 + q^{2n+1})`
  have heuler := tprod_one_add_pow_odd_mul_tprod_one_add_pow_even_mul_tprod_one_sub_pow_odd
    (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ)
  rw [one_sub_modularLambda_eq_tprod_div_tprod hτ, modularLambda_eq_mul_tprod_div_tprod hτ,
    eq_inv_of_mul_eq_one_right heuler]
  have hOP := left_ne_zero_of_mul_eq_one heuler
  have hO := left_ne_zero_of_mul hOP
  have hP := right_ne_zero_of_mul hOP
  field_simp

end TauCeti.ModularForm
