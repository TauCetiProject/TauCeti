/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Derived global sections along an open immersion

Let `f : X ⟶ Y` be a flat morphism of schemes over a commutative ring `R`, for instance an open
immersion. Global sections of a pushforward are global sections on the source
(`Scheme.Modules.pushforwardCompGlobalSectionsBaseIso`), and `f_*` sends K-injective complexes to
K-injective complexes, being right adjoint to the exact pullback functor. Hence derived global
sections on `Y` of the total direct image are derived global sections on `X`:

`RΓ(Y, Rf_* L) ≅ RΓ(X, L)` for `L ∈ D(𝒪_X)`

(`Scheme.Hom.totalDirectImageCompDerivedGlobalSectionsIso`). For an open immersion `j : U ⟶ X`,
composing with the unit `K ⟶ Rj_* (K|_U)` of the derived adjunction `j^* ⊣ Rj_*` gives the
restriction map

`RΓ(X, K) ⟶ RΓ(U, K|_U)` for `K ∈ D(𝒪_X)`

(`Scheme.Hom.derivedGlobalSectionsRestrict`).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' w'' u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

section Flat

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of R))]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
  [HasDerivedCategory.{w''} (ModuleCat.{u} R)]

/-- **Derived global sections of a total direct image along a flat morphism**: for a flat
morphism `f : X ⟶ Y` over `R`, for instance an open immersion, `RΓ(Y, Rf_* L) ≅ RΓ(X, L)`
naturally in `L ∈ D(𝒪_X)`. It is the inverse of the comparison
`R(Γ(Y, -) ∘ f_*) ≅ RΓ(Y, -) ∘ Rf_*`, which holds because `f_*` is right adjoint to the exact
pullback functor, followed by the identification `Γ(Y, f_* -) ≅ Γ(X, -)` of global sections. -/
def totalDirectImageCompDerivedGlobalSectionsIso :
    f.totalDirectImage ⋙ derivedGlobalSections R Y ≅ derivedGlobalSections R X :=
  ((pushforward f).rightDerivedFunctorCompIsoOfAdjunction (globalSectionsBaseFunctor R Y)
      (pullbackPushforwardAdjunction f)).symm ≪≫
    NatIso.rightDerivedFunctor (pushforwardCompGlobalSectionsBaseIso f)

/-- The identification `RΓ(Y, Rf_* L) ≅ RΓ(X, L)` is the inverse of the composite comparison for
`Γ(Y, -) ∘ f_*`, followed by the identification of global sections of a pushforward. -/
lemma totalDirectImageCompDerivedGlobalSectionsIso_hom :
    (f.totalDirectImageCompDerivedGlobalSectionsIso R).hom =
      ((pushforward f).rightDerivedFunctorCompIsoOfAdjunction (globalSectionsBaseFunctor R Y)
          (pullbackPushforwardAdjunction f)).inv ≫
        (NatIso.rightDerivedFunctor (pushforwardCompGlobalSectionsBaseIso f)).hom :=
  (rfl)

end Flat

variable (R : Type u) [CommRing R] {U X : Scheme.{u}} [X.Over (Spec (.of R))]
  [U.Over (Spec (.of R))] (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of R))]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} U.Modules]
  [HasDerivedCategory.{w''} (ModuleCat.{u} R)]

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
