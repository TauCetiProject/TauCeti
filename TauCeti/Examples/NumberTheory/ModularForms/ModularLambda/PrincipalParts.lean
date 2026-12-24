/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.ModularLambda.FunctionRing

/-!
# Checks for principal parts at the three cusps of `Γ(2)`

The function `f = 16 / λ - 16 / (1 - λ)` is a weak form of weight `0` on `Γ(2)`, anti-invariant
under `S`, which normalizes `Γ(2)`: `f ∣[0] S = -f`. In `t = exp (π i τ)` its principal parts at
`∞`, `0`, `1` are `t⁻¹`, `-t⁻¹` and `0`. The sign at `0` is the sign of `S`. Every weak form with
these principal parts is `f` plus a constant.
-/

public section

open Filter Topology UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.Gamma2PrincipalParts

/-- `f = 16 / λ - 16 / (1 - λ)` is anti-invariant under `S`, with principal parts `t⁻¹`, `-t⁻¹`
and `0` at `∞`, `0` and `1`, and it is the only such weak form up to a constant. -/
example :
    let f : ℍ → ℂ := fun τ ↦ 16 / modularLambda τ - 16 / (1 - modularLambda τ)
    IsWeakForm (Gamma 2) 0 f ∧ f ∣[(0 : ℤ)] ModularGroup.S = -f ∧
      (UpperHalfPlane.laurentQExpansion 2 f).coeff (-1) = 1 ∧
      (∀ n < -1, (UpperHalfPlane.laurentQExpansion 2 f).coeff n = 0) ∧
      (UpperHalfPlane.laurentQExpansion 2 (f ∣[(0 : ℤ)] ModularGroup.S)).coeff (-1) = -1 ∧
      (∀ n < 0, (UpperHalfPlane.laurentQExpansion 2
        (f ∣[(0 : ℤ)] (ModularGroup.T * ModularGroup.S))).coeff n = 0) := by
  intro f
  have hlam : Tendsto (fun τ : ℍ ↦ modularLambda τ) atImInfty (𝓝 0) :=
    tendsto_modularLambda.comp UpperHalfPlane.tendsto_coe_atImInfty
  have hS (τ : ℍ) : modularLambda ↑(ModularGroup.S • τ) = 1 - modularLambda τ := by
    rw [ModularGroup.coe_S_smul, modularLambda_neg_one_div τ.im_pos]
  have hTS (τ : ℍ) : modularLambda ↑((ModularGroup.T * ModularGroup.S) • τ) =
      (modularLambda τ - 1) / modularLambda τ := by
    simpa using modularLambda_T_mul_S_mul_T_zpow_smul 0 τ
  -- The two generators are weak forms, being in `ℂ[λ, λ⁻¹, (1 - λ)⁻¹]`.
  have hy : IsWeakForm (Gamma 2) 0 (fun τ : ℍ ↦ 16 / modularLambda τ) := by
    rw [isWeakForm_Gamma_two_iff_mem_adjoin]
    convert Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp) :
      (fun τ : ℍ ↦ modularLambda τ)⁻¹ ∈ Algebra.adjoin ℂ {fun τ : ℍ ↦ modularLambda τ,
        (fun τ : ℍ ↦ modularLambda τ)⁻¹, (1 - fun τ : ℍ ↦ modularLambda τ)⁻¹}) (16 : ℂ) using 1
    funext τ
    simp [div_eq_mul_inv]
  have hy₀ : IsWeakForm (Gamma 2) 0 (fun τ : ℍ ↦ 16 / (1 - modularLambda τ)) := by
    rw [isWeakForm_Gamma_two_iff_mem_adjoin]
    convert Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp) :
      (1 - fun τ : ℍ ↦ modularLambda τ)⁻¹ ∈ Algebra.adjoin ℂ {fun τ : ℍ ↦ modularLambda τ,
        (fun τ : ℍ ↦ modularLambda τ)⁻¹, (1 - fun τ : ℍ ↦ modularLambda τ)⁻¹}) (16 : ℂ) using 1
    funext τ
    simp [div_eq_mul_inv]
  have hf : IsWeakForm (Gamma 2) 0 f := hy.sub hy₀
  have hm {g : ℍ → ℂ} (hg : IsWeakForm (Gamma 2) 0 g) :
      MeromorphicAt (UpperHalfPlane.cuspFunction 2 g) 0 := by
    exact_mod_cast hg.meromorphicAt_cuspFunction_level
  have hfS : f ∣[(0 : ℤ)] ModularGroup.S = -f := by
    rw [TauCeti.ModularForm.SL_slash_zero]
    funext τ
    simp only [f, Pi.neg_apply, hS, sub_sub_cancel]
    ring
  -- `16 / (1 - λ)` is bounded at `∞`, so it adds no principal part there.
  have hy₀b : IsBoundedAtImInfty (fun τ : ℍ ↦ 16 / (1 - modularLambda τ)) :=
    (((hlam.const_sub (1 : ℂ)).inv₀ (by norm_num)).const_mul (16 : ℂ)).isBigO_one ℝ |>.congr_left
      fun τ ↦ by simp [div_eq_mul_inv]
  have hlaur (n : ℤ) (hn : n < 0) : (UpperHalfPlane.laurentQExpansion 2 f).coeff n =
      (UpperHalfPlane.laurentQExpansion 2 (fun τ : ℍ ↦ 16 / modularLambda τ)).coeff n := by
    have hfeq : f = (fun τ : ℍ ↦ 16 / modularLambda τ) - fun τ : ℍ ↦ 16 / (1 - modularLambda τ) :=
      rfl
    rw [hfeq, UpperHalfPlane.laurentQExpansion_sub (hm hy) (hm hy₀), HahnSeries.coeff_sub,
      laurentQExpansion_coeff_eq_zero_of_isBoundedAtImInfty hy₀ hy₀b hn, sub_zero]
  obtain ⟨h1, hlow⟩ := laurentQExpansion_sixteen_div_modularLambda_coeff
  refine ⟨hf, hfS, by rw [hlaur _ (by norm_num), h1],
    fun n hn ↦ by rw [hlaur n (by omega), hlow n hn], ?_, fun n hn ↦ ?_⟩
  · rw [hfS, UpperHalfPlane.laurentQExpansion_neg (hm hf), HahnSeries.coeff_neg,
      hlaur _ (by norm_num), h1]
  · -- At the cusp `1`, `f (T S τ) = 16 λ / (λ - 1) - 16 λ → 0`.
    refine laurentQExpansion_coeff_eq_zero_of_isBoundedAtImInfty
      (hf.slash_of_normal _) ?_ hn
    have h := (((hlam.const_mul (16 : ℂ)).div (hlam.sub_const 1) (by norm_num)).sub
      (hlam.const_mul (16 : ℂ)))
    rw [mul_zero, zero_div, sub_zero] at h
    refine (h.congr fun τ ↦ ?_).isBigO_one ℝ
    rw [TauCeti.ModularForm.SL_slash_zero]
    change _ = 16 / modularLambda ↑((ModularGroup.T * ModularGroup.S) • τ) -
      16 / (1 - modularLambda ↑((ModularGroup.T * ModularGroup.S) • τ))
    have h0 := modularLambda_ne_zero τ.im_pos
    have h1' : modularLambda τ - 1 ≠ 0 := sub_ne_zero.mpr (modularLambda_ne_one τ.im_pos)
    rw [hTS, Pi.div_apply]
    field_simp
    ring

/-- The principal parts `t⁻²` at `∞`, `-t⁻¹` at `0` and `3 t⁻¹` at `1` are realized by a weak form
of weight `0` on `Γ(2)`. -/
example : ∃ f : ℍ → ℂ, IsWeakForm (Gamma 2) 0 f ∧ ∀ n < 0,
    (UpperHalfPlane.laurentQExpansion 2 f).coeff n =
      (HahnSeries.single (-2) (1 : ℂ) : LaurentSeries ℂ).coeff n ∧
    (UpperHalfPlane.laurentQExpansion 2 (f ∣[(0 : ℤ)] ModularGroup.S)).coeff n =
      (HahnSeries.single (-1) (-1 : ℂ) : LaurentSeries ℂ).coeff n ∧
    (UpperHalfPlane.laurentQExpansion 2 (f ∣[(0 : ℤ)] (ModularGroup.T * ModularGroup.S))).coeff n =
      (HahnSeries.single (-1) (3 : ℂ) : LaurentSeries ℂ).coeff n :=
  exists_isWeakForm_laurentQExpansion_coeff_eq _ _ _ (N := 2)
    (fun n hn ↦ HahnSeries.coeff_single_of_ne (by omega))
    (fun n hn ↦ HahnSeries.coeff_single_of_ne (by omega))
    (fun n hn ↦ HahnSeries.coeff_single_of_ne (by omega))

/-- Two weak forms of weight `0` on `Γ(2)` with the same principal parts at `∞`, `0` and `1` differ
by a constant. -/
example {f g : ℍ → ℂ} (hf : IsWeakForm (Gamma 2) 0 f) (hg : IsWeakForm (Gamma 2) 0 g)
    (h : ∀ n < 0, (UpperHalfPlane.laurentQExpansion 2 g).coeff n =
        (UpperHalfPlane.laurentQExpansion 2 f).coeff n ∧
      (UpperHalfPlane.laurentQExpansion 2 (g ∣[(0 : ℤ)] ModularGroup.S)).coeff n =
        (UpperHalfPlane.laurentQExpansion 2 (f ∣[(0 : ℤ)] ModularGroup.S)).coeff n ∧
      (UpperHalfPlane.laurentQExpansion 2
        (g ∣[(0 : ℤ)] (ModularGroup.T * ModularGroup.S))).coeff n =
        (UpperHalfPlane.laurentQExpansion 2 (f ∣[(0 : ℤ)] (ModularGroup.T * ModularGroup.S))).coeff
          n) :
    ∃ c : ℂ, g = f + Function.const ℍ c := by
  have hm {F : ℍ → ℂ} (hF : IsWeakForm (Gamma 2) 0 F) :
      MeromorphicAt (UpperHalfPlane.cuspFunction 2 F) 0 := by
    exact_mod_cast hF.meromorphicAt_cuspFunction_level
  obtain ⟨c, hc⟩ := exists_eq_const_of_laurentQExpansion_coeff_eq_zero (hg.sub hf) fun n hn ↦
    ⟨by rw [UpperHalfPlane.laurentQExpansion_sub (hm hg) (hm hf), HahnSeries.coeff_sub,
        (h n hn).1, sub_self],
      by rw [SlashAction.sub_slash, UpperHalfPlane.laurentQExpansion_sub
          (hm (hg.slash_of_normal _)) (hm (hf.slash_of_normal _)), HahnSeries.coeff_sub,
          (h n hn).2.1, sub_self],
      by rw [SlashAction.sub_slash, UpperHalfPlane.laurentQExpansion_sub
          (hm (hg.slash_of_normal _)) (hm (hf.slash_of_normal _)), HahnSeries.coeff_sub,
          (h n hn).2.2, sub_self]⟩
  exact ⟨c, by rw [← hc, add_sub_cancel]⟩

end TauCeti.Examples.Gamma2PrincipalParts
