/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularLambda.Basic
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GammaTwo

/-!
# The modular `λ` function is a weak modular function on `Γ(2)`

The modular `λ` function is holomorphic on the upper half-plane and invariant under `Γ(2)`. At the
cusps of `Γ(2)` it tends to `0`, `1` or `∞`; at the cusps where it has a pole, the pole is simple
in the nome `q = exp (π i τ)` of the cusp, so `λ` grows like `exp (π Im τ)` there. Hence `λ` is a
weak form of weight `0` on `Γ(2)` (`TauCeti.ModularForm.isWeakForm_modularLambda`), a weakly
holomorphic modular function of level `2`. This is what lets `λ` and the rational functions of `λ`
regular on the upper half-plane enter the spans of weak modular functions of Calegari, Dimitrov and
Tang's proof of the unbounded denominators theorem.

## Main results

* `TauCeti.ModularForm.isWeakForm_modularLambda`: `λ` is a weak form of weight `0` on `Γ(2)`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, (1.0.2), p. 628, and §4.2, p. 655.
-/

public section

open Complex Filter Topology Asymptotics ModularGroup MatrixGroups Real
open scoped UpperHalfPlane ModularForm

namespace TauCeti.ModularForm

/-- At a cusp of `Γ(2)` equivalent to `1`, `λ(g τ)` is `O(exp (π Im τ))` as `Im τ → ∞`: there
`λ(g τ) = (λ(τ + m) - 1) / λ(τ + m)` for some integer `m`, and `λ(τ + m)` is asymptotic to
`16 exp (π i (τ + m))`. -/
private theorem isBigO_modularLambda_smul_of_odd {g : SL(2, ℤ)} (ha : Odd (g 0 0))
    (hc : Odd (g 1 0)) :
    (fun τ : ℍ ↦ modularLambda ↑(g • τ)) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (π * τ.im) := by
  obtain ⟨γ, hγ, m, rfl⟩ :=
    CongruenceSubgroup.exists_mem_Gamma_two_eq_mul_T_mul_S_mul_T_zpow ha hc
  set σ : ℍ → ℂ := fun τ ↦ ((T ^ m • τ : ℍ) : ℂ)
  have hσim (τ : ℍ) : (σ τ).im = τ.im := by rw [UpperHalfPlane.coe_im, im_T_zpow_smul]
  have hσ : Tendsto σ UpperHalfPlane.atImInfty (comap im atTop) := by
    refine tendsto_comap_iff.2 ?_
    rw [show im ∘ σ = UpperHalfPlane.im from funext hσim]
    exact tendsto_comap
  set e : ℍ → ℂ := fun τ ↦ cexp (π * I * σ τ)
  have he (τ : ℍ) : ‖(e τ)⁻¹‖ = Real.exp (π * τ.im) := by
    rw [norm_inv, Complex.norm_exp, ← Real.exp_neg]
    congr 1
    simp [Complex.mul_re, hσim]
  -- With `x = λ(τ + m)`, the function is `(x - 1) / x`, and `x / e → 16`.
  have hx := tendsto_modularLambda_div_exp.comp hσ
  have hx₀ := tendsto_modularLambda.comp hσ
  have heq (τ : ℍ) : modularLambda ↑((γ * T * S * T ^ m) • τ) =
      (modularLambda (σ τ) - 1) * (e τ / modularLambda (σ τ)) * (e τ)⁻¹ := by
    have hne : modularLambda (σ τ) ≠ 0 := modularLambda_ne_zero (T ^ m • τ).im_pos
    have he₀ : e τ ≠ 0 := Complex.exp_ne_zero _
    have hστ : modularLambda ↑(T ^ m • τ) = modularLambda (σ τ) := rfl
    rw [mul_smul, mul_smul, mul_smul, modularLambda_smul hγ, coe_T_smul,
      modularLambda_add_one (S • T ^ m • τ).im_pos, coe_S_smul,
      modularLambda_neg_one_div (T ^ m • τ).im_pos, hστ]
    generalize modularLambda (σ τ) = x at hne ⊢
    generalize e τ = y at he₀ ⊢
    rw [show (1 : ℂ) - x - 1 = -x by ring, div_neg, mul_assoc, div_mul_eq_mul_div,
      mul_inv_cancel₀ he₀]
    ring
  have hb : (fun τ ↦ (modularLambda (σ τ) - 1) * (e τ / modularLambda (σ τ)))
      =O[UpperHalfPlane.atImInfty] fun _ ↦ (1 : ℝ) := by
    refine Tendsto.isBigO_one ℝ (c := ((0 - 1) * 16⁻¹ : ℂ)) ?_
    refine (hx₀.sub_const 1).mul ((hx.inv₀ (by norm_num)).congr fun τ ↦ ?_)
    simp only [Function.comp_apply, inv_div]
    rfl
  refine ((hb.mul (isBigO_of_le _ fun τ ↦ (he τ).trans_le (Real.le_norm_self _))).congr_left
    fun τ ↦ (heq τ).symm).trans ?_
  simp only [one_mul]
  exact isBigO_refl _ _

/-- **`λ` is a weak modular function on `Γ(2)`**: it is holomorphic on the upper half-plane,
invariant under `Γ(2)`, and grows at most like `exp (π Im τ)` at every cusp. -/
theorem isWeakForm_modularLambda :
    IsWeakForm (CongruenceSubgroup.Gamma 2) 0 fun τ ↦ modularLambda τ where
  mdifferentiable := mdifferentiable_modularLambda
  slash_eq _ hγ := modularLambda_slash hγ
  exists_isBigO_exp g := by
    have hslash : ((fun τ : ℍ ↦ modularLambda τ) ∣[(0 : ℤ)] g) =
        fun τ ↦ modularLambda ((g • τ : ℍ) : ℂ) := by
      ext τ
      rw [_root_.ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    rw [hslash]
    rcases Int.even_or_odd (g 1 0) with hc | hc
    · exact ⟨0, by simpa using (tendsto_modularLambda_smul_nhds_zero hc).isBigO_one ℝ⟩
    rcases Int.even_or_odd (g 0 0) with ha | ha
    · exact ⟨0, by simpa using (tendsto_modularLambda_smul_nhds_one ha).isBigO_one ℝ⟩
    exact ⟨π, isBigO_modularLambda_smul_of_odd ha hc⟩

end TauCeti.ModularForm
