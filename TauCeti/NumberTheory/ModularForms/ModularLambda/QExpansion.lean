/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Coordinate
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# The integral `q`-expansion of the modular lambda function

In the nome `q = exp (π i τ)`, the normalized modular function `λ / 16` has expansion
`q (E(q) E(q⁴)² / E(q²)³)⁸`, where `E(q) = ∏_{n ≥ 1} (1 - q^n)`. This is the
complex image of the integral formal coordinate.

The function `1 - λ` has the expansion `(E(q)² E(q⁴) / E(q²)³)⁸`, from its product formula
(`TauCeti.ModularForm.one_sub_modularLambda_eq_tprod_div_tprod`). Comparing the two expansions of
`1 - λ` gives the identity `1 - 16 x = (E(q)² E(q⁴) / E(q²)³)⁸` of integral power series, where
`x = λ / 16` is the integral formal coordinate
(`TauCeti.ModularForm.one_sub_sixteen_mul_modularLambdaCoordinate`). Also `λ (1 - λ) / 16` has the
integral expansion `x (1 - 16 x)`.

## Main results

* `TauCeti.ModularForm.analyticAt_cuspFunction_modularLambda_div_sixteen`: the cusp function
  of `λ / 16` is analytic at zero. Its values are
  `TauCeti.ModularForm.cuspFunction_modularLambda_div_sixteen_zero` and
  `TauCeti.ModularForm.cuspFunction_modularLambda_div_sixteen_qParam`.
* `TauCeti.ModularForm.modularLambdaCoordinate_map_eq_qExpansion`: the width-two expansion
  is obtained by mapping the integral coordinate to `ℂ`.
* `TauCeti.ModularForm.analyticAt_cuspFunction_modularLambda_mul_one_sub_div_sixteen`: the cusp
  function of `λ (1 - λ) / 16` is analytic at zero.
* `TauCeti.ModularForm.modularLambdaCoordinate_mul_one_sub_sixteen_mul_map_eq_qExpansion`: the
  width-two expansion of `λ (1 - λ) / 16` is the image of the integral series `x (1 - 16 x)`.
* `TauCeti.ModularForm.one_sub_sixteen_mul_modularLambdaCoordinate`: the integral product formula
  `1 - 16 x = (E(q)² E(q⁴) / E(q²)³)⁸`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), §1.1.3.
-/

public noncomputable section

open Complex PowerSeries
open scoped UpperHalfPlane

namespace TauCeti.ModularForm

private theorem modularLambda_div_sixteen_eq_euler {τ : ℂ} (hτ : 0 < τ.im) :
    modularLambda τ / 16 = cexp (Real.pi * I * τ) *
      (eulerFunction (cexp (Real.pi * I * τ)) *
        eulerFunction (cexp (Real.pi * I * τ) ^ 4) ^ 2 *
        (eulerFunction (cexp (Real.pi * I * τ) ^ 2))⁻¹ ^ 3) ^ 8 := by
  rw [modularLambda_eq_mul_tprod hτ]
  set q := cexp (Real.pi * I * τ)
  have hq : ‖q‖ < 1 := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ
  rw [tprod_one_sub_pow_odd_eq_eulerFunction_div hq,
    tprod_one_add_pow_even_eq_eulerFunction_div hq]
  ring

private def normalizedLambdaEuler : ℂ → ℂ :=
  (fun q ↦ q) * (eulerFunction * (fun q : ℂ ↦ eulerFunction (q ^ 4)) ^ 2 *
    (fun q : ℂ ↦ eulerFunction (q ^ 2))⁻¹ ^ 3) ^ 8

-- Use the same analyticity rules for the product and the Taylor rewrites of its factors.
local macro "prove_lambda_euler_analytic" : tactic =>
  `(tactic| (
    have hE := analyticAt_eulerFunction_zero (𝕜 := ℂ)
    have h₂ := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) 2
    have h₄ := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) 4
    fun_prop (disch := simp)))

private theorem analyticAt_normalizedLambdaEuler : AnalyticAt ℂ normalizedLambdaEuler 0 := by
  unfold normalizedLambdaEuler
  prove_lambda_euler_analytic

/-- `λ / 16` is `normalizedLambdaEuler` evaluated at the width-two parameter `q = exp (π i τ)`. -/
private theorem modularLambda_div_sixteen_eq_normalizedLambdaEuler (τ : ℍ) :
    modularLambda τ / 16 = normalizedLambdaEuler (Function.Periodic.qParam 2 τ) := by
  rw [modularLambda_div_sixteen_eq_euler τ.im_pos]
  simp only [Periodic.exp_pi_mul_I_mul_eq_qParam_two, normalizedLambdaEuler,
    Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]

/-- The width-two cusp function of `λ / 16` is analytic at the origin. -/
theorem analyticAt_cuspFunction_modularLambda_div_sixteen :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16)) 0 := by
  simp only [modularLambda_div_sixteen_eq_normalizedLambdaEuler]
  exact TauCeti.UpperHalfPlane.analyticAt_cuspFunction_comp_qParam 2
    analyticAt_normalizedLambdaEuler

/-- The width-two cusp function of `λ / 16` takes the value `λ(τ) / 16` at `q = exp (π i τ)`. -/
@[simp]
theorem cuspFunction_modularLambda_div_sixteen_qParam (τ : ℍ) :
    UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16)
      (Function.Periodic.qParam 2 τ) = modularLambda τ / 16 :=
  UpperHalfPlane.eq_cuspFunction τ two_ne_zero (UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    simp only [UpperHalfPlane.coe_vadd, ofReal_ofNat]
    rw [add_comm, modularLambda_add_two])

/-- The width-two cusp function of `λ / 16` vanishes at the origin. -/
@[simp]
theorem cuspFunction_modularLambda_div_sixteen_zero :
    UpperHalfPlane.cuspFunction 2 (fun τ : ℍ ↦ modularLambda τ / 16) 0 = 0 :=
  UpperHalfPlane.IsZeroAtImInfty.cuspFunction_apply_zero
    (by simpa [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, Function.comp_def] using
      (tendsto_modularLambda.comp UpperHalfPlane.tendsto_coe_atImInfty).div_const 16)
    two_pos

private theorem taylorSeries_normalizedLambdaEuler :
    taylorSeries normalizedLambdaEuler 0 =
      modularLambdaCoordinate.toPowerSeries.map (Int.castRingHom ℂ) := by
  have hId : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
  simp (disch := first | assumption | decide | prove_lambda_euler_analytic | (simp; done)) only
    [normalizedLambdaEuler, taylorSeries_mul, taylorSeries_pow, taylorSeries_inv, taylorSeries_id,
      taylorSeries_eulerFunction, taylorSeries_eulerFunction_comp_pow]
  rw [modularLambdaCoordinate_toPowerSeries]
  simp only [map_mul, map_pow, map_X, map_invOfUnit_ringHom, map_one, map_expand,
    map_pentagonalSeries]
  rw [invOfUnit_eq' _ _ (by simp)]

/-- The integral formal coordinate is the width-two `q`-expansion of `λ / 16`. -/
theorem modularLambdaCoordinate_map_eq_qExpansion :
    modularLambdaCoordinate.toPowerSeries.map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2 (fun τ : ℍ ↦ modularLambda τ / 16) := by
  simp only [modularLambda_div_sixteen_eq_normalizedLambdaEuler]
  rw [TauCeti.UpperHalfPlane.qExpansion_comp_qParam two_pos analyticAt_normalizedLambdaEuler,
    taylorSeries_normalizedLambdaEuler]

private theorem analyticAt_one_sub_sixteen_smul_normalizedLambdaEuler :
    AnalyticAt ℂ ((fun _ : ℂ ↦ (1 : ℂ)) - (16 : ℂ) • normalizedLambdaEuler) 0 :=
  analyticAt_const.sub analyticAt_normalizedLambdaEuler.const_smul

private theorem taylorSeries_one_sub_sixteen_smul_normalizedLambdaEuler :
    taylorSeries ((fun _ : ℂ ↦ (1 : ℂ)) - (16 : ℂ) • normalizedLambdaEuler) 0 =
      (1 - 16 * modularLambdaCoordinate.toPowerSeries).map (Int.castRingHom ℂ) := by
  rw [taylorSeries_sub analyticAt_const analyticAt_normalizedLambdaEuler.const_smul,
    taylorSeries_const, taylorSeries_const_smul _ analyticAt_normalizedLambdaEuler,
    taylorSeries_normalizedLambdaEuler]
  simp only [map_sub, map_mul, map_one, map_ofNat]

/-- `λ (1 - λ) / 16` is `ψ (1 - 16 ψ)`, with `ψ = normalizedLambdaEuler`, evaluated at the width-two
parameter `q = exp (π i τ)`. -/
private theorem modularLambda_mul_one_sub_div_sixteen_eq_normalizedLambdaEuler (τ : ℍ) :
    modularLambda τ * (1 - modularLambda τ) / 16 =
      (normalizedLambdaEuler * ((fun _ : ℂ ↦ (1 : ℂ)) - (16 : ℂ) • normalizedLambdaEuler))
        (Function.Periodic.qParam 2 τ) := by
  rw [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← modularLambda_div_sixteen_eq_normalizedLambdaEuler]
  ring

/-- The width-two cusp function of `λ (1 - λ) / 16` is analytic at the origin. -/
theorem analyticAt_cuspFunction_modularLambda_mul_one_sub_div_sixteen :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2
      (fun τ : ℍ ↦ modularLambda τ * (1 - modularLambda τ) / 16)) 0 := by
  simp only [modularLambda_mul_one_sub_div_sixteen_eq_normalizedLambdaEuler]
  exact TauCeti.UpperHalfPlane.analyticAt_cuspFunction_comp_qParam 2
    (analyticAt_normalizedLambdaEuler.mul analyticAt_one_sub_sixteen_smul_normalizedLambdaEuler)

/-- The integral series `x (1 - 16 x)`, with `x = λ / 16` the integral formal coordinate, is the
width-two `q`-expansion of `λ (1 - λ) / 16`. -/
theorem modularLambdaCoordinate_mul_one_sub_sixteen_mul_map_eq_qExpansion :
    (modularLambdaCoordinate.toPowerSeries *
        (1 - 16 * modularLambdaCoordinate.toPowerSeries)).map (Int.castRingHom ℂ) =
      UpperHalfPlane.qExpansion 2
        (fun τ : ℍ ↦ modularLambda τ * (1 - modularLambda τ) / 16) := by
  simp only [modularLambda_mul_one_sub_div_sixteen_eq_normalizedLambdaEuler]
  rw [TauCeti.UpperHalfPlane.qExpansion_comp_qParam two_pos (analyticAt_normalizedLambdaEuler.mul
      analyticAt_one_sub_sixteen_smul_normalizedLambdaEuler),
    taylorSeries_mul analyticAt_normalizedLambdaEuler
      analyticAt_one_sub_sixteen_smul_normalizedLambdaEuler, taylorSeries_normalizedLambdaEuler,
    taylorSeries_one_sub_sixteen_smul_normalizedLambdaEuler, map_mul]

/-! ### The product formula for `1 - λ` -/

/-- `1 - λ = (E(q)² E(q⁴) / E(q²)³)⁸` with `q = exp (π i τ)`, from the product formula
`1 - λ = (∏ (1 - q^{2n+1}) / ∏ (1 + q^{2n+1}))⁸`. -/
private theorem one_sub_modularLambda_eq_euler {τ : ℂ} (hτ : 0 < τ.im) :
    1 - modularLambda τ = (eulerFunction (cexp (Real.pi * I * τ)) ^ 2 *
      eulerFunction (cexp (Real.pi * I * τ) ^ 4) *
        (eulerFunction (cexp (Real.pi * I * τ) ^ 2))⁻¹ ^ 3) ^ 8 := by
  rw [one_sub_modularLambda_eq_tprod_div_tprod hτ]
  set q := cexp (Real.pi * I * τ)
  have hq : ‖q‖ < 1 := TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ
  -- by Euler's identity `∏ (1 + q^{2n+1})` is the inverse of `∏ (1 + q^{2n+2}) ∏ (1 - q^{2n+1})`
  have heuler := tprod_one_add_pow_odd_mul_tprod_one_add_pow_even_mul_tprod_one_sub_pow_odd hq
  rw [mul_assoc] at heuler
  rw [eq_inv_of_mul_eq_one_left heuler, tprod_one_sub_pow_odd_eq_eulerFunction_div hq,
    tprod_one_add_pow_even_eq_eulerFunction_div hq, div_inv_eq_mul]
  ring

private def oneSubLambdaEuler : ℂ → ℂ :=
  (eulerFunction ^ 2 * (fun q : ℂ ↦ eulerFunction (q ^ 4)) *
    (fun q : ℂ ↦ eulerFunction (q ^ 2))⁻¹ ^ 3) ^ 8

private theorem analyticAt_oneSubLambdaEuler : AnalyticAt ℂ oneSubLambdaEuler 0 := by
  unfold oneSubLambdaEuler
  prove_lambda_euler_analytic

private theorem one_sub_modularLambda_eq_oneSubLambdaEuler (τ : ℍ) :
    1 - modularLambda τ = oneSubLambdaEuler (Function.Periodic.qParam 2 τ) := by
  rw [one_sub_modularLambda_eq_euler τ.im_pos]
  simp only [Periodic.exp_pi_mul_I_mul_eq_qParam_two, oneSubLambdaEuler,
    Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]

/-- **The integral product formula for `1 - λ`**: the series `1 - 16 x`, where `x = λ / 16` is
the integral formal coordinate, is `(E(q)² E(q⁴) / E(q²)³)⁸` in `ℤ⟦q⟧`. -/
theorem one_sub_sixteen_mul_modularLambdaCoordinate :
    1 - 16 * modularLambdaCoordinate.toPowerSeries =
      ((pentagonalSeries ℤ) ^ 2 * (pentagonalSeries ℤ).expand 4 (by decide) *
        ((pentagonalSeries ℤ).expand 2 two_ne_zero).invOfUnit 1 ^ 3) ^ 8 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  -- `1 - λ` is both `oneSubLambdaEuler` and `1 - 16 (λ / 16)` at the parameter `q`
  have hfun : (fun τ : ℍ ↦ oneSubLambdaEuler (Function.Periodic.qParam 2 τ)) =
      fun τ : ℍ ↦ ((fun _ : ℂ ↦ (1 : ℂ)) - (16 : ℂ) • normalizedLambdaEuler)
        (Function.Periodic.qParam 2 τ) := by
    funext τ
    rw [← one_sub_modularLambda_eq_oneSubLambdaEuler, Pi.sub_apply, Pi.smul_apply,
      ← modularLambda_div_sixteen_eq_normalizedLambdaEuler, smul_eq_mul]
    ring
  have key := congrArg (UpperHalfPlane.qExpansion 2) hfun
  rw [TauCeti.UpperHalfPlane.qExpansion_comp_qParam two_pos analyticAt_oneSubLambdaEuler,
    TauCeti.UpperHalfPlane.qExpansion_comp_qParam two_pos
      analyticAt_one_sub_sixteen_smul_normalizedLambdaEuler,
    taylorSeries_one_sub_sixteen_smul_normalizedLambdaEuler] at key
  simp (disch := first | assumption | decide | prove_lambda_euler_analytic | (simp; done)) only
    [oneSubLambdaEuler, taylorSeries_mul, taylorSeries_pow, taylorSeries_inv,
      taylorSeries_eulerFunction, taylorSeries_eulerFunction_comp_pow] at key
  rw [← key]
  simp only [map_mul, map_pow, map_invOfUnit_ringHom, map_expand, map_pentagonalSeries]
  rw [invOfUnit_eq' _ _ (by simp)]

end TauCeti.ModularForm
