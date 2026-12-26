/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion

/-!
# Restriction of derived global sections to an open

For an open immersion `j : U ⟶ X` of schemes over a commutative ring `R`, composing `RΓ(X, -)` of
the unit `K ⟶ Rj_* (K|_U)` of the derived adjunction `j^* ⊣ Rj_*` with the identification
`RΓ(X, Rj_* (K|_U)) ≅ RΓ(U, K|_U)` (`Scheme.Hom.totalDirectImageCompDerivedGlobalSectionsIso`,
which holds for any flat morphism) gives the restriction map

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

/-- On the class of a complex `K`, the restriction `RΓ(X, K) ⟶ RΓ(U, K|_U)` is induced by the
restriction of sections, applied termwise: precomposed with the comparison `Γ(X, K) ⟶ RΓ(X, K)`,
it is `Γ(X, -)` of the unit `K ⟶ j_* (K|_U)` followed by `Γ(X, j_* (K|_U)) ≅ Γ(U, K|_U)`, the
comparison `Γ(U, K|_U) ⟶ RΓ(U, K|_U)`, and the identification of derived restriction on
complexes. -/
@[reassoc]
lemma derivedGlobalSectionsRestrict_app_fac (K : HomotopyCategory X.Modules (.up ℤ)) :
    (globalSectionsBaseFunctor R X).rightDerivedFunctorUnith.app K ≫
        (j.derivedGlobalSectionsRestrict R).app (Qh.obj K) =
      Qh.map (((globalSectionsBaseFunctor R X).mapHomotopyCategory (.up ℤ)).map
            (((restrictAdjunction j).mapHomotopyCategory (.up ℤ)).unit.app K) ≫
          ((pushforward j).mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app
            (((Modules.restrictFunctor j).mapHomotopyCategory (.up ℤ)).obj K) ≫
          (NatIso.mapHomotopyCategory (pushforwardCompGlobalSectionsBaseIso j) (.up ℤ)).hom.app
            (((Modules.restrictFunctor j).mapHomotopyCategory (.up ℤ)).obj K)) ≫
        (globalSectionsBaseFunctor R U).rightDerivedFunctorUnith.app
          (((Modules.restrictFunctor j).mapHomotopyCategory (.up ℤ)).obj K) ≫
        (derivedGlobalSections R U).map
          ((Modules.restrictFunctor j).mapDerivedCategoryFactorsh.inv.app K) := by
  have hu : j.derivedRestrictAdjunction.unit.app (Qh.obj K) =
      Qh.map (((restrictAdjunction j).mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        (pushforward j).rightDerivedFunctorUnith.app
          (((Modules.restrictFunctor j).mapHomotopyCategory (.up ℤ)).obj K) ≫
        j.totalDirectImage.map
          ((Modules.restrictFunctor j).mapDerivedCategoryFactorsh.inv.app K) := by
    rw [← reassoc_of% j.derivedRestrictAdjunction_unit_fac_app K, ← Functor.map_comp,
      Iso.hom_inv_id_app]
    simp
  have h₁ := (globalSectionsBaseFunctor R X).rightDerivedFunctorUnith.naturality
    (((restrictAdjunction j).mapHomotopyCategory (.up ℤ)).unit.app K)
  have h₂ : (derivedGlobalSections R X).map (j.totalDirectImage.map
        ((Modules.restrictFunctor j).mapDerivedCategoryFactorsh.inv.app K)) ≫
      (j.totalDirectImageCompDerivedGlobalSectionsIso R).hom.app
        (j.derivedRestrict.obj (Qh.obj K)) =
      (j.totalDirectImageCompDerivedGlobalSectionsIso R).hom.app
          (Qh.obj (((Modules.restrictFunctor j).mapHomotopyCategory (.up ℤ)).obj K)) ≫
        (derivedGlobalSections R U).map
          ((Modules.restrictFunctor j).mapDerivedCategoryFactorsh.inv.app K) :=
    (j.totalDirectImageCompDerivedGlobalSectionsIso R).hom.naturality _
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₁
  simp only [derivedGlobalSectionsRestrict_app, hu, Functor.map_comp, Category.assoc]
  rw [h₂, ← reassoc_of% h₁, totalDirectImageCompDerivedGlobalSectionsIso_hom_app_fac_assoc]
  simp only [Functor.map_comp, Category.assoc]

end AlgebraicGeometry.Scheme.Hom
