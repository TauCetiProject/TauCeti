/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Exponential growth under the normalized derivative

This file collects basic facts about the normalized derivative `D = (2πi)⁻¹ d/dτ`
(`Derivative.normalizedDerivOfComplex`) on exponentials `τ ↦ exp (c * τ)` and exponential growth
bounds at `i∞`.

## Main results

* `Derivative.mdifferentiable_exp_mul`: `τ ↦ exp (c * τ)` is holomorphic on `ℍ`.
* `Derivative.normalizedDerivOfComplex_exp_mul`:
  `D (τ ↦ exp (c * τ)) = (c / (2πi)) • (τ ↦ exp (c * τ))`.
* `Derivative.normalizedDerivOfComplex_isBigO_exp`: `D` preserves exponential growth bounds
  `O(exp (C * Im τ))` at `i∞` for holomorphic functions on `ℍ`.
-/

public section

open UpperHalfPlane Filter Asymptotics
open scoped Manifold

namespace Derivative

/-- For any `c : ℂ`, the exponential function `τ ↦ exp (c * τ)` is holomorphic on `ℍ`. -/
theorem mdifferentiable_exp_mul (c : ℂ) :
    MDiff (fun τ : ℍ ↦ Complex.exp (c * (τ : ℂ))) := fun τ ↦
  ((hasDerivAt_id (τ : ℂ)).const_mul c).cexp.differentiableAt.mdifferentiableAt.comp
    τ τ.mdifferentiable_coe

/-- The normalized derivative `D = (2πi)⁻¹ d/dτ` maps `τ ↦ exp (c * τ)` to
`(c / (2πi)) • (τ ↦ exp (c * τ))`. -/
theorem normalizedDerivOfComplex_exp_mul (c : ℂ) :
    normalizedDerivOfComplex (fun τ : ℍ ↦ Complex.exp (c * (τ : ℂ))) =
      (c / (2 * Real.pi * Complex.I)) • fun τ : ℍ ↦ Complex.exp (c * (τ : ℂ)) := by
  ext τ
  have hd : HasDerivAt ((fun τ : ℍ ↦ Complex.exp (c * (τ : ℂ))) ∘ ofComplex)
      (c * Complex.exp (c * (τ : ℂ))) (τ : ℂ) := by
    have h0 : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z))
        (c * Complex.exp (c * (τ : ℂ))) (τ : ℂ) := by
      simpa [mul_comm] using ((hasDerivAt_id (τ : ℂ)).const_mul c).cexp
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [ofComplex_apply_of_im_pos hz]
  simp only [normalizedDerivOfComplex, hd.deriv, Pi.smul_apply, smul_eq_mul]
  ring

/-- If `F : ℍ → ℂ` is holomorphic on `ℍ` and satisfies an exponential growth bound
`F =O[atImInfty] (fun τ ↦ exp (C * Im τ))`, then its normalized derivative `D F` satisfies the
same exponential growth bound. -/
theorem normalizedDerivOfComplex_isBigO_exp {F : ℍ → ℂ} (hF : MDiff F) {C : ℝ}
    (hC : F =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    normalizedDerivOfComplex F =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  let c : ℂ := (C : ℂ) * Complex.I
  let e : ℍ → ℂ := fun τ ↦ Complex.exp (c * (τ : ℂ))
  have he_norm (τ : ℍ) : ‖e τ‖ = Real.exp (-C * τ.im) := by simp [e, c, Complex.norm_exp]
  have hprod_bdd : IsBoundedAtImInfty (e * F) := by
    have he_O : e =O[atImInfty] fun τ ↦ Real.exp (-C * τ.im) :=
      isBigO_of_le _ fun τ ↦ by simp [he_norm τ, Real.abs_exp]
    exact (he_O.mul hC).congr_right fun τ ↦ by simp [← Real.exp_add]
  have hDprod := isBoundedAtImInfty_normalizedDerivOfComplex
    ((mdifferentiable_exp_mul c).mul hF) hprod_bdd
  have heDF : IsBoundedAtImInfty (e * normalizedDerivOfComplex F) := by
    have hDe : normalizedDerivOfComplex e = (C / (2 * Real.pi) : ℂ) • e := by
      dsimp only [e]
      rw [normalizedDerivOfComplex_exp_mul c]
      congr 1
      dsimp only [c]
      rw [mul_div_mul_right _ _ Complex.I_ne_zero]
    have heq : e * normalizedDerivOfComplex F =
        normalizedDerivOfComplex (e * F) - (C / (2 * Real.pi) : ℂ) • (e * F) := by
      rw [normalizedDerivOfComplex_mul e F (mdifferentiable_exp_mul c) hF, hDe, smul_mul_assoc]
      ring
    rw [heq]
    exact hDprod.sub (hprod_bdd.const_smul_left _)
  have heinv_O : (fun τ : ℍ ↦ (e τ)⁻¹) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) :=
    isBigO_of_le _ fun τ ↦ by simp [norm_inv, he_norm τ, ← Real.exp_neg, Real.abs_exp]
  refine (heinv_O.mul heDF).congr (fun τ ↦ ?_) (fun τ ↦ by simp)
  simp [e, Complex.exp_ne_zero]

end Derivative

end
