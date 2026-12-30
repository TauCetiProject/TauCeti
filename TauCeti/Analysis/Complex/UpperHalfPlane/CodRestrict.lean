/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Submodule
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Holomorphic maps into closed submodules

Codomain restriction to a closed complex submodule preserves and reflects holomorphy
on the upper half-plane.
-/

public section

namespace Submodule

open UpperHalfPlane
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map into a closed complex submodule is holomorphic iff its ambient map is holomorphic. -/
theorem mdifferentiable_upperHalfPlane_codRestrict_iff (p : Submodule ℂ E)
    (hp : IsClosed (p : Set E))
    {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, p) (Set.codRestrict F p hF) ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F := by
  exact forall_congr' fun τ ↦ by
    rw [TauCeti.UpperHalfPlane.mdifferentiableAt_iff_differentiableAt_comp_ofComplex,
      hp.differentiableAt_submodule_iff,
      TauCeti.UpperHalfPlane.mdifferentiableAt_iff_differentiableAt_comp_ofComplex]
    simp only [Function.comp_def, Set.val_codRestrict_apply]

end Submodule
