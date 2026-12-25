/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion

/-!
# Derived global sections along an open immersion

Let `j : U ⟶ X` be an open immersion of schemes over a commutative ring `R`. Global sections of a
pushforward are global sections on the source
(`Scheme.Modules.pushforwardCompGlobalSectionsBaseIso`), and `j_*` sends K-injective complexes to
K-injective complexes, being right adjoint to the exact restriction functor. Hence derived global
sections on `X` of the total direct image are derived global sections on `U`:

`RΓ(X, Rj_* L) ≅ RΓ(U, L)` for `L ∈ D(𝒪_U)`

(`Scheme.Hom.totalDirectImageCompDerivedGlobalSectionsIso`). Composing with the unit
`K ⟶ Rj_* (K|_U)` of the derived adjunction `j^* ⊣ Rj_*` gives the restriction map

`RΓ(X, K) ⟶ RΓ(U, K|_U)` for `K ∈ D(𝒪_X)`

(`Scheme.Hom.derivedGlobalSectionsRestrict`).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' w'' u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable (R : Type u) [CommRing R] {U X : Scheme.{u}} [X.Over (Spec (.of R))]
  [U.Over (Spec (.of R))] (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of R))]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} U.Modules]
  [HasDerivedCategory.{w''} (ModuleCat.{u} R)]

/-- **Derived global sections of a total direct image along an open immersion**: for an open
immersion `j : U ⟶ X` over `R`, `RΓ(X, Rj_* L) ≅ RΓ(U, L)` naturally in `L ∈ D(𝒪_U)`. It is the
inverse of the comparison `R(Γ(X, -) ∘ j_*) ≅ RΓ(X, -) ∘ Rj_*`, which holds because `j_*` is right
adjoint to the exact restriction functor, followed by the identification
`Γ(X, j_* -) ≅ Γ(U, -)` of global sections. -/
def totalDirectImageCompDerivedGlobalSectionsIso :
    j.totalDirectImage ⋙ derivedGlobalSections R X ≅ derivedGlobalSections R U :=
  ((pushforward j).rightDerivedFunctorCompIsoOfAdjunction (globalSectionsBaseFunctor R X)
      (restrictAdjunction j)).symm ≪≫
    NatIso.rightDerivedFunctor (pushforwardCompGlobalSectionsBaseIso j)

/-- The identification `RΓ(X, Rj_* L) ≅ RΓ(U, L)` is the inverse of the composite comparison for
`Γ(X, -) ∘ j_*`, followed by the identification of global sections of a pushforward. -/
lemma totalDirectImageCompDerivedGlobalSectionsIso_hom :
    (j.totalDirectImageCompDerivedGlobalSectionsIso R).hom =
      ((pushforward j).rightDerivedFunctorCompIsoOfAdjunction (globalSectionsBaseFunctor R X)
          (restrictAdjunction j)).inv ≫
        (NatIso.rightDerivedFunctor (pushforwardCompGlobalSectionsBaseIso j)).hom :=
  (rfl)

/-- **Restriction of derived global sections to an open**: the natural map
`RΓ(X, K) ⟶ RΓ(U, K|_U)` for an open immersion `j : U ⟶ X` over `R`, given by `RΓ(X, -)` applied to
the unit `K ⟶ Rj_* (K|_U)` of the derived adjunction `j^* ⊣ Rj_*`, followed by
`totalDirectImageCompDerivedGlobalSectionsIso`. -/
def derivedGlobalSectionsRestrict :
    derivedGlobalSections R X ⟶ j.derivedRestrict ⋙ derivedGlobalSections R U :=
  Functor.whiskerRight j.derivedRestrictAdjunction.unit (derivedGlobalSections R X) ≫
    Functor.whiskerLeft j.derivedRestrict (j.totalDirectImageCompDerivedGlobalSectionsIso R).hom

/-- The component of `derivedGlobalSectionsRestrict` at `K`: `RΓ(X, -)` applied to the unit
`K ⟶ Rj_* (K|_U)`, followed by `RΓ(X, Rj_* (K|_U)) ≅ RΓ(U, K|_U)`. -/
lemma derivedGlobalSectionsRestrict_app (K : DerivedCategory X.Modules) :
    (j.derivedGlobalSectionsRestrict R).app K =
      (derivedGlobalSections R X).map (j.derivedRestrictAdjunction.unit.app K) ≫
        (j.totalDirectImageCompDerivedGlobalSectionsIso R).hom.app (j.derivedRestrict.obj K) :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
