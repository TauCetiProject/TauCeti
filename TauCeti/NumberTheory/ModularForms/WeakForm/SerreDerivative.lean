/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Discriminant
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart

/-!
# The Serre derivative on weak forms

For a weak form `f` of weight `k`, the Serre derivative is holomorphic on the upper half-plane,
transforms in weight `k + 2`, and has at most exponential growth at every cusp. This gives a
changing-weight linear map on weak forms for every subgroup of `SL₂(ℤ)`.
-/

public section

open Asymptotics Complex Filter Real UpperHalfPlane ModularForm
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

noncomputable section

/-- The scalar Serre derivative preserves weak forms and increases the weight by two. -/
theorem IsWeakForm.serreDerivative {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {f : UpperHalfPlane → ℂ} (hf : IsWeakForm Γ k f) :
    IsWeakForm Γ (k + 2) (Derivative.serreDerivative (k : ℂ) f) where
  mdifferentiable := Derivative.serreDerivative_mdifferentiable _ hf.mdifferentiable
  slash_eq γ hγ :=
    Derivative.serreDerivative_slash_invariant hf.mdifferentiable (hf.slash_eq γ hγ)
  exists_isBigO_exp g := by
    rw [Derivative.serreDerivative_slash_equivariant hf.mdifferentiable]
    obtain ⟨C, hC⟩ := hf.exists_isBigO_exp g
    let m : ℕ := ⌈C / (2 * Real.pi)⌉₊
    have hm : C ≤ 2 * Real.pi * m :=
      (div_le_iff₀' Real.two_pi_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_rfl))
    have hΔ : discriminant =O[atImInfty]
        fun τ ↦ Real.exp (-(2 * Real.pi) * τ.im) := by
      simpa [neg_mul] using CuspFormClass.exp_decay_atImInfty
        (h := 1) CuspForm.discriminant one_pos one_mem_strictPeriods_SL
    have hb : IsBoundedAtImInfty ((f ∣[k] g) * discriminant ^ m) := by
      refine (hC.mul (hΔ.pow m)).trans (isBigO_of_le _ fun τ ↦ ?_)
      simp [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_one_iff]
      nlinarith [τ.im_pos]
    have hfg : MDiff (f ∣[k] g) := by
      rw [ModularForm.SL_slash]
      exact hf.mdifferentiable.slash k _
    have hΔdiff : MDiff discriminant := by
      rw [← CuspForm.coe_discriminant]
      exact CuspForm.discriminant.holo'
    have hmul : Derivative.serreDerivative ((k : ℂ) + 12 * m)
        ((f ∣[k] g) * discriminant ^ m) =
        Derivative.serreDerivative (k : ℂ) (f ∣[k] g) * discriminant ^ m := by
      rw [Derivative.serreDerivative_mul _ _ hfg (hΔdiff.pow m),
        Derivative.serreDerivative_discriminant_pow]
      simp
    have hb' : IsBoundedAtImInfty
        (Derivative.serreDerivative (k : ℂ) (f ∣[k] g) * discriminant ^ m) := by
      rw [← hmul]
      exact Derivative.isBoundedAtImInfty_serreDerivative _
        (hfg.mul (hΔdiff.pow m)) hb
    obtain ⟨CΔ, hΔinv⟩ :=
      ((isWeakForm_inv_discriminant.pow m).exists_isBigO_exp 1)
    rw [SlashAction.slash_one] at hΔinv
    refine ⟨CΔ, ?_⟩
    change (Derivative.serreDerivative (k : ℂ) (f ∣[k] g) * discriminant ^ m) =O[atImInfty]
      (1 : UpperHalfPlane → ℝ) at hb'
    simpa [Pi.mul_apply, discriminant_ne_zero] using hb'.mul hΔinv

/-- The Serre derivative as a changing-weight complex-linear map on weak forms. -/
noncomputable def weakFormSerreDerivative (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :
    weakFormCarrier Γ k →ₗ[ℂ] weakFormCarrier Γ (k + 2) where
  toFun f := ⟨Derivative.serreDerivative (k : ℂ) f,
    (mem_weakFormCarrier_iff Γ (k + 2) _).mpr <|
      ((mem_weakFormCarrier_iff Γ k f).mp f.property).serreDerivative⟩
  map_add' f g := by
    apply Subtype.ext
    exact Derivative.serreDerivative_add (k : ℂ)
      ((mem_weakFormCarrier_iff Γ k f).mp f.property).mdifferentiable
      ((mem_weakFormCarrier_iff Γ k g).mp g.property).mdifferentiable
  map_smul' c f := by
    apply Subtype.ext
    exact Derivative.serreDerivative_smul (k : ℂ) c
      ((mem_weakFormCarrier_iff Γ k f).mp f.property).mdifferentiable

@[simp]
theorem weakFormSerreDerivative_apply (Γ : Subgroup SL(2, ℤ))
    (k : ℤ) (f : weakFormCarrier Γ k) :
    weakFormSerreDerivative Γ k f = Derivative.serreDerivative (k : ℂ) f := (rfl)

end

end TauCeti
