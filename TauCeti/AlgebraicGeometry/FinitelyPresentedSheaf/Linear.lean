/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Linear
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-!
# The linear category of finitely presented sheaves on a scheme over a ring

For a scheme `X` over a commutative ring `R`, the category of finitely presented sheaves on `X` is
`R`-linear, as a full subcategory of the category of `𝒪_X`-modules. Morphisms `E ⟶ G` are the global
sections of `𝓗om(E, G)`, so on a proper scheme over a Noetherian ring they form a finitely generated
module.

## Main declarations

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.homLinearEquiv`: for a scheme over `R`, the
  `R`-linear equivalence `Hom(E, G) ≃ H⁰(X, 𝓗om(E, G))`.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.finite_hom`: on a proper scheme over a
  Noetherian ring `R`, the `R`-module `Hom(E, G)` is finitely generated.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Section 6.
-/

public section

open CategoryTheory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  _root_.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- The category of finitely presented sheaves on a scheme over `R` is `R`-linear, as a full
subcategory of `X.Modules`. The priority is below the default, as for
`AlgebraicGeometry.Scheme.Modules.instLinear`. -/
noncomputable instance (priority := 900) : Linear R (FinitelyPresentedSheaf X) :=
  Linear.fullSubcategory (C := X.Modules) _

/-- The inclusion of finitely presented sheaves into sheaves of modules is `R`-linear. -/
instance : (toModules X).Linear R where
  map_smul _ _ := rfl

/-- Morphisms `E ⟶ G` of finitely presented sheaves on a scheme over `R` are the global sections of
`𝓗om(E, G)`, `R`-linearly. -/
noncomputable def homLinearEquiv (E G : FinitelyPresentedSheaf X) :
    (E ⟶ G) ≃ₗ[R] Cohomology ((ihom ((toModules X).obj E)).obj ((toModules X).obj G)) 0 :=
  ((toModules X).homLinearEquiv R E G).trans (homLinearEquivCohomologyZeroIhom R _ _)

/-- The class in `H⁰(X, 𝓗om(E, G))` of a morphism of finitely presented sheaves is that of the
underlying morphism of sheaves of modules. -/
@[simp]
lemma homLinearEquiv_apply {E G : FinitelyPresentedSheaf X} (f : E ⟶ G) :
    homLinearEquiv R E G f = homAddEquivCohomologyZeroIhom _ _ ((toModules X).map f) := by
  rw [homLinearEquiv, LinearEquiv.trans_apply, Functor.homLinearEquiv_apply,
    homLinearEquivCohomologyZeroIhom_apply]

/-- On a proper scheme over a Noetherian ring `R`, the morphisms between two coherent sheaves form a
finitely generated `R`-module. -/
theorem finite_hom [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))]
    (E G : FinitelyPresentedSheaf X) : Module.Finite R (E ⟶ G) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have := finite_cohomology_of_isProper R
    ((ihom ((toModules X).obj E)).obj ((toModules X).obj G)) 0
  exact .equiv (homLinearEquiv R E G).symm

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
