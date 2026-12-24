/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
public import TauCeti.NumberTheory.ModularForms.MulDiscriminant
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Gamma.Two
import TauCeti.NumberTheory.ModularForms.ModularLambda.ImaginaryAxis

/-!
# The cusp forms `(λ - c) Δ` of weight `12` on `Γ(2)`

The modular function `λ` is invariant under `Γ(2)` in weight `0` and holomorphic on the upper
half-plane, but it is not a modular form: at the three cusps of `Γ(2)` it tends to `0` (the class
of `∞`), to `1` (the class of `0`), and it has a pole at the class of `1`. Multiplying by the
discriminant `Δ = η²⁴` removes the pole. At the cusp `1`, `λ(T S T^m τ) = (x - 1) / x` with
`x = λ(τ + m) ~ 16 e^{π i (τ + m)}`, so `λ` grows like `e^{π Im τ}` there, while `Δ` decays like
`e^{-2 π Im τ}`. So for every constant `c` the function `(λ - c) Δ` vanishes at every cusp, and it
is a cusp form of weight `12` on `Γ(2)` (`TauCeti.ModularForm.modularLambdaSubMulDiscriminant`).
Neither `λ` nor `λ - c` is itself a cusp form, or even bounded at the cusp `1`; the vanishing at
the cusps comes only from `Δ`.

For `c = ½` the inversion law `λ(-1/τ) = 1 - λ(τ)` makes the form anti-invariant under `S`:
`(λ - ½) Δ ∣[12] S = -(λ - ½) Δ`, and the form is not zero because `λ` is not constant. Thus it is a
nonzero cusp form on `Γ(2)` changed in sign by `S`, which normalizes `Γ(2)` with `S² = -I ∈ Γ(2)`.

## Main declarations

* `TauCeti.ModularForm.modularLambdaSubMulDiscriminant c`: the cusp form `(λ - c) Δ` of weight
  `12` on `Γ(2)`.
* `TauCeti.ModularForm.modularLambdaSubMulDiscriminant_slash_S`: for `c = ½` it changes sign under
  `S`.
* `TauCeti.ModularForm.modularLambdaSubMulDiscriminant_ne_zero`: it is never zero.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Corollary 1.4.2
  (`Δ` has no zeros on `ℍ`) and §3.2 (`Δ = (2π)¹² η²⁴ = (2π)¹² q ∏ (1 - qⁿ)²⁴`; Mathlib's
  `discriminant` is `η²⁴`, without the constant).
-/

public section

open Complex Filter Topology Asymptotics UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped Real ModularForm MatrixGroups Manifold

namespace TauCeti.ModularForm

/-- At the cusp `1` of `Γ(2)`: `Δ(τ) / λ(τ + m) → 0` as `Im τ → ∞`, since `λ(τ + m)` is
asymptotic to `16 e^{π i (τ + m)}` and `Δ(τ) = O(e^{-2 π Im τ})`. -/
private theorem tendsto_discriminant_div_modularLambda_T_zpow_smul (m : ℤ) :
    Tendsto (fun τ : ℍ ↦ _root_.ModularForm.discriminant τ / modularLambda ↑(T ^ m • τ))
      atImInfty (𝓝 0) := by
  set e : ℍ → ℂ := fun τ ↦ cexp (π * I * ↑(T ^ m • τ))
  -- `λ(τ + m) / e(τ) → 16`, so `e(τ) / λ(τ + m) → 1 / 16`.
  have hlam : Tendsto (fun τ : ℍ ↦ modularLambda ↑(T ^ m • τ) / e τ) atImInfty (𝓝 16) :=
    tendsto_modularLambda_div_exp.comp (UpperHalfPlane.tendsto_coe_T_zpow_smul m)
  have hinv : Tendsto (fun τ : ℍ ↦ e τ / modularLambda ↑(T ^ m • τ)) atImInfty (𝓝 16⁻¹) := by
    simpa [inv_div] using hlam.inv₀ (by norm_num)
  -- `Δ(τ) / e(τ) = O(e^{-π Im τ}) → 0`.
  have hΔ : (fun τ : ℍ ↦ _root_.ModularForm.discriminant τ) =O[atImInfty]
      fun τ ↦ Real.exp (-(π * ((24 : ℕ) : ℤ) / 12) * τ.im) := by
    simpa [_root_.ModularForm.discriminant, zpow_natCast] using
      isBigO_eta_zpow_atImInfty ((24 : ℕ) : ℤ)
  have he : (fun τ : ℍ ↦ (e τ)⁻¹) =O[atImInfty] fun τ ↦ Real.exp (π * τ.im) := by
    refine isBigO_of_le _ fun τ ↦ le_of_eq ?_
    have hre : (↑π * I * ((T ^ m • τ : ℍ) : ℂ)).re = -(π * τ.im) := by
      have him : ((T ^ m • τ : ℍ) : ℂ).im = τ.im := by
        rw [UpperHalfPlane.coe_im, ModularGroup.im_T_zpow_smul]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, him]
      ring
    rw [norm_inv, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_neg, hre,
      neg_neg]
  have hdecay : Tendsto (fun τ : ℍ ↦ Real.exp (-(π * ((24 : ℕ) : ℤ) / 12) * τ.im) *
      Real.exp (π * τ.im)) atImInfty (𝓝 0) := by
    have h : (fun τ : ℍ ↦ Real.exp (-(π * ((24 : ℕ) : ℤ) / 12) * τ.im) * Real.exp (π * τ.im)) =
        fun τ ↦ Real.exp (-(π * τ.im)) := funext fun τ ↦ by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.const_mul_atTop Real.pi_pos).comp tendsto_comap)
  have hΔe : Tendsto (fun τ : ℍ ↦ _root_.ModularForm.discriminant τ * (e τ)⁻¹) atImInfty
      (𝓝 0) :=
    (hΔ.mul he).trans_tendsto hdecay
  have h := hΔe.mul hinv
  rw [zero_mul] at h
  refine h.congr fun τ ↦ ?_
  have he0 : e τ ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- **`(λ - c) Δ` vanishes at every cusp.** For every `γ ∈ SL(2, ℤ)`, the slash of `(λ - c) Δ`
by `γ` in weight `12` tends to `0` at `i∞`. -/
private theorem isZeroAtImInfty_modularLambda_sub_mul_discriminant_slash (c : ℂ)
    (γ : SL(2, ℤ)) :
    IsZeroAtImInfty
      (((fun τ : ℍ ↦ modularLambda τ - c) * _root_.ModularForm.discriminant) ∣[(12 : ℤ)] γ) := by
  rw [show (12 : ℤ) = 0 + 12 by norm_num, _root_.ModularForm.mul_slash_SL2,
    ModularForm.discriminant_slash, SL_slash_zero]
  have hΔ : Tendsto _root_.ModularForm.discriminant atImInfty (𝓝 0) :=
    _root_.ModularForm.discriminant_isZeroAtImInfty
  -- The left column of `γ` is not even in both entries, since `det γ = 1`.
  have hcol : ¬ (Even (γ 0 0) ∧ Even (γ 1 0)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two, ha, hb] at hdet
    have h2 : (2 : ℤ) ∣ 1 := ⟨a * γ 1 1 - γ 0 1 * b, by linear_combination -hdet⟩
    omega
  change Tendsto (fun τ : ℍ ↦ (modularLambda ((γ • τ : ℍ) : ℂ) - c) *
    _root_.ModularForm.discriminant τ) atImInfty (𝓝 0)
  rcases Int.even_or_odd (γ 1 0) with hc | hc
  · have h := ((tendsto_modularLambda_smul_nhds_zero hc).sub_const c).mul hΔ
    rwa [mul_zero] at h
  rcases Int.even_or_odd (γ 0 0) with ha | ha
  · have h := ((tendsto_modularLambda_smul_nhds_one ha).sub_const c).mul hΔ
    rwa [mul_zero] at h
  -- At the cusp `1`: `λ(γ τ) = (x - 1) / x` with `x = λ(τ + m)`.
  obtain ⟨δ, hδ, m, rfl⟩ := CongruenceSubgroup.exists_mem_Gamma_two_eq_mul_T_mul_S_mul_T_zpow ha hc
  have h := (hΔ.const_mul (1 - c)).sub (tendsto_discriminant_div_modularLambda_T_zpow_smul m)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun τ ↦ ?_
  have hx : modularLambda ↑(T ^ m • τ) ≠ 0 := modularLambda_ne_zero (T ^ m • τ).im_pos
  rw [show δ * T * S * T ^ m = δ * (T * S * T ^ m) by simp only [mul_assoc], mul_smul,
    modularLambda_smul hδ, modularLambda_T_mul_S_mul_T_zpow_smul]
  field_simp
  ring

/-- **The cusp form `(λ - c) Δ` of weight `12` on `Γ(2)`.** The pole of `λ` at the cusp `1` is
cancelled by the zero of `Δ`, so `(λ - c) Δ` vanishes at every cusp. -/
noncomputable def modularLambdaSubMulDiscriminant (c : ℂ) :
    CuspForm ((CongruenceSubgroup.Gamma 2).map (mapGL ℝ)) 12 where
  toFun := (fun τ : ℍ ↦ modularLambda τ - c) * _root_.ModularForm.discriminant
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := hA
    change ((fun τ : ℍ ↦ modularLambda τ - c) * _root_.ModularForm.discriminant) ∣[(12 : ℤ)] γ = _
    rw [show (12 : ℤ) = 0 + 12 by norm_num, _root_.ModularForm.mul_slash_SL2,
      ModularForm.discriminant_slash, SL_slash_zero]
    congr 1
    funext τ
    simp only [modularLambda_smul hγ]
  holo' := (mdifferentiable_modularLambda.sub mdifferentiable_const).mul
    CuspForm.discriminant.holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ isZeroAtImInfty_modularLambda_sub_mul_discriminant_slash c γ

@[simp]
theorem coe_modularLambdaSubMulDiscriminant (c : ℂ) :
    ⇑(modularLambdaSubMulDiscriminant c) =
      (fun τ : ℍ ↦ modularLambda τ - c) * _root_.ModularForm.discriminant :=
  (rfl)

/-- **`(λ - ½) Δ` changes sign under `S`**, by the inversion law `λ(-1/τ) = 1 - λ(τ)`. -/
theorem modularLambdaSubMulDiscriminant_slash_S :
    ⇑(modularLambdaSubMulDiscriminant (1 / 2)) ∣[(12 : ℤ)] S =
      -⇑(modularLambdaSubMulDiscriminant (1 / 2)) := by
  rw [coe_modularLambdaSubMulDiscriminant, show (12 : ℤ) = 0 + 12 by norm_num,
    _root_.ModularForm.mul_slash_SL2, ModularForm.discriminant_slash, SL_slash_zero]
  funext τ
  simp only [Pi.mul_apply, Pi.neg_apply, coe_S_smul, modularLambda_neg_one_div τ.im_pos]
  ring

/-- `(λ - c) Δ` is never zero: `Δ` has no zeros on `ℍ`, and `λ` is not constant, since
`λ(i t) → 0` as `t → ∞` while `λ(i) = ½`. -/
theorem modularLambdaSubMulDiscriminant_ne_zero (c : ℂ) :
    modularLambdaSubMulDiscriminant c ≠ 0 := by
  intro h
  have hconst (τ : ℍ) : modularLambda τ = c := by
    have := congrArg (fun F : CuspForm _ 12 ↦ F τ) h
    simp only [coe_modularLambdaSubMulDiscriminant, zero_apply] at this
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp this).resolve_right (_root_.ModularForm.discriminant_ne_zero τ))
  have hI : c = 1 / 2 := (hconst UpperHalfPlane.I).symm.trans modularLambda_I
  have h' : (fun t : ℝ ↦ modularLambda (I * t)) =ᶠ[atTop] fun _ ↦ c :=
    (eventually_gt_atTop 0).mono fun t ht ↦ hconst ⟨I * t, by simpa using ht⟩
  have := tendsto_nhds_unique (tendsto_modularLambda_I_mul_atTop.congr' h') tendsto_const_nhds
  rw [hI] at this
  norm_num at this

end TauCeti.ModularForm
