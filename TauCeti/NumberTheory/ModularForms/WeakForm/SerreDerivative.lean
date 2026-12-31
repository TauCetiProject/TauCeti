/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Basic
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
    exact ⟨C, isBigO_exp_serreDerivative _ (hf.slash g).mdifferentiable hC⟩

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
