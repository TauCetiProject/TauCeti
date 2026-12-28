/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Global sections of a finite locally free direct image

Let `X` be a scheme over `Spec R` and `Q` a module on `X` whose direct image on `Spec R` is finite
locally free. Then the `R`-module `Γ(X, Q)` is finitely generated and projective
(`finite_projective_globalSections_of_isFiniteLocallyFree_pushforward`). In particular, if `R` is
nontrivial, every basis of `Γ(X, Q)` is finite. Nothing is assumed about `X` or `Q` themselves.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- If the direct image on `Spec R` of a module `Q` on `X` is finite locally free, then `Γ(X, Q)` is
a finitely generated projective `R`-module. -/
theorem finite_projective_globalSections_of_isFiniteLocallyFree_pushforward {X : Scheme.{u}}
    {R : Type u} [CommRing R] [X.Over (Spec (.of R))] (Q : X.Modules)
    (h : isFiniteLocallyFree (Spec (.of R)) ((pushforward (X ↘ Spec (.of R))).obj Q)) :
    Module.Finite R Γ(Q, ⊤) ∧ Module.Projective R Γ(Q, ⊤) := by
  let p := X ↘ Spec (.of R)
  let N := (pushforward p).obj Q
  let e : (moduleSpecΓFunctor (R := .of R)).obj N ≃ₗ[R] Γ(Q, ⊤) :=
    N.globalSectionsModuleSpecΓLinearEquiv.symm ≪≫ₗ
      pushforwardGlobalSectionsBaseLinearEquiv R p Q
  obtain ⟨_, _⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ (R := .of R) ⟨N, h⟩
  exact ⟨.equiv e, .of_equiv e⟩

end AlgebraicGeometry.Scheme.Modules
