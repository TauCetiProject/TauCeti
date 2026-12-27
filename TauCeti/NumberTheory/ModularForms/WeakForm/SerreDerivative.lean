/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative.Basic

/-!
# The Serre derivative of a weak modular form

The Serre derivative preserves weak modularity on every subgroup. Exponential growth is
preserved separately at each cusp, using the existing scalar derivative growth estimate.
-/

public section

open scoped Manifold MatrixGroups
open UpperHalfPlane ModularForm

namespace TauCeti

/-- The Serre derivative of a weak form of weight `k` on any subgroup has weight `k + 2`. -/
theorem IsWeakForm.serreDerivative {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) : IsWeakForm Γ (k + 2) (Derivative.serreDerivative k f) where
  mdifferentiable := Derivative.serreDerivative_mdifferentiable _ hf.mdifferentiable
  slash_eq γ hγ := Derivative.serreDerivative_slash_invariant hf.mdifferentiable (hf.slash_eq γ hγ)
  exists_isBigO_exp g := by
    obtain ⟨C, hC⟩ := hf.exists_isBigO_exp g
    refine ⟨C, ?_⟩
    rw [Derivative.serreDerivative_slash_equivariant hf.mdifferentiable]
    exact isBigO_exp_serreDerivative _ (hf.slash g).mdifferentiable hC

end TauCeti
