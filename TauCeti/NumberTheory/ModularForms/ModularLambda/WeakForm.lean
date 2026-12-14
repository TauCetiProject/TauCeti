/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
public import TauCeti.NumberTheory.ModularForms.WeakForm
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GammaTwo

/-!
# The modular lambda function is a weak modular function on `Γ(2)`

The modular lambda function `λ` is holomorphic on the upper half-plane and invariant under
`Γ(2)`. At the three cusps of `Γ(2)` it tends to `0`, `1` and `∞`. At the cusps where it has a
pole, `λ(g τ) = 1 - 1 / λ(τ + m)` for some integer `m`
(`TauCeti.ModularForm.modularLambda_mul_T_mul_S_mul_T_zpow_smul`), and
`1 / λ(τ) = O(exp (π Im τ))` because `λ(τ) / exp (π i τ) → 16`. So `λ` grows at most
exponentially at every cusp: it is a weak form of weight `0` on `Γ(2)`, with a simple pole in
`q = exp (π i τ)` at the cusps equivalent to `1`.

## Main results

* `TauCeti.ModularForm.isWeakForm_modularLambda`: `λ` is a weak form of weight `0` on `Γ(2)`.
-/

public section

open Complex Filter Topology ModularGroup Asymptotics
open scoped Real MatrixGroups UpperHalfPlane

namespace TauCeti.ModularForm

/-- `1 / λ(τ) = O(exp (π Im τ))` at `i∞`, since `λ(τ) / exp (π i τ) → 16`. -/
private theorem isBigO_inv_modularLambda :
    (fun τ : ℍ ↦ (modularLambda τ)⁻¹) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (π * τ.im) := by
  have him : Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty atTop := tendsto_comap
  have hcoe : Tendsto (fun τ : ℍ ↦ (τ : ℂ)) UpperHalfPlane.atImInfty (comap im atTop) :=
    tendsto_comap_iff.2 <| by simpa only [Function.comp_def, UpperHalfPlane.coe_im] using him
  have hlim := (tendsto_modularLambda_div_exp.comp hcoe).inv₀ (by norm_num)
  have hexp : (fun τ : ℍ ↦ (cexp (π * I * τ))⁻¹) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (π * τ.im) :=
    isBigO_of_le _ fun τ ↦ by
      rw [norm_inv, Complex.norm_exp, ← Real.exp_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
      simp
  refine ((hlim.isBigO_one ℝ).mul hexp).congr (fun τ ↦ ?_) fun τ ↦ one_mul _
  simp only [Function.comp_apply, inv_div]
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_div]

/-- **`λ` is a weak modular function on `Γ(2)`**: it is a weak form of weight `0` on `Γ(2)`, so
its translate by any `g ∈ SL₂(ℤ)` grows at most exponentially at `i∞`. -/
theorem isWeakForm_modularLambda :
    IsWeakForm (CongruenceSubgroup.Gamma 2) 0 fun τ : ℍ ↦ modularLambda τ where
  mdifferentiable := mdifferentiable_modularLambda
  slash_eq _ := modularLambda_slash
  exists_isBigO_exp g := by
    refine ⟨π, ?_⟩
    rw [ModularForm.SL_slash_zero]
    have hone := TauCeti.UpperHalfPlane.one_isBigO_exp_mul_im (l := UpperHalfPlane.atImInfty)
      Real.pi_pos.le
    rcases Int.even_or_odd (g 1 0) with hc | hc
    · exact (tendsto_modularLambda_smul_nhds_zero hc).isBigO_one ℝ |>.trans hone
    rcases Int.even_or_odd (g 0 0) with ha | ha
    · exact (tendsto_modularLambda_smul_nhds_one ha).isBigO_one ℝ |>.trans hone
    -- At a cusp equivalent to `1`, `λ(g τ) = 1 - 1 / λ(τ + m)`.
    obtain ⟨γ, hγ, m, rfl⟩ :=
      CongruenceSubgroup.exists_mem_Gamma_two_eq_mul_T_mul_S_mul_T_zpow ha hc
    have hinv : (fun τ : ℍ ↦ (modularLambda ↑(T ^ m • τ))⁻¹) =O[UpperHalfPlane.atImInfty]
        fun τ ↦ Real.exp (π * τ.im) := by
      have hT : Tendsto (fun τ : ℍ ↦ T ^ m • τ) UpperHalfPlane.atImInfty
          UpperHalfPlane.atImInfty :=
        tendsto_comap_iff.2 <| by
          simp only [Function.comp_def, im_T_zpow_smul]
          exact tendsto_comap
      simpa only [Function.comp_def, im_T_zpow_smul] using
        isBigO_inv_modularLambda.comp_tendsto hT
    exact ((isBigO_const_one ℝ (1 : ℂ) _).trans hone |>.sub hinv).congr
      (fun τ ↦ (modularLambda_mul_T_mul_S_mul_T_zpow_smul hγ m τ).symm) fun _ ↦ rfl

end TauCeti.ModularForm
