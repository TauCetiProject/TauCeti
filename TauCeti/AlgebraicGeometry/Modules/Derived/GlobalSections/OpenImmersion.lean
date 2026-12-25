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

/-- On the class of a complex `L`, the identification `RΓ(Y, Rf_* L) ≅ RΓ(X, L)` is induced by the
identification `Γ(Y, f_* L) ≅ Γ(X, L)` of global sections, applied termwise: precomposed with the
comparisons `Γ(Y, f_* L) ⟶ RΓ(Y, f_* L) ⟶ RΓ(Y, Rf_* L)`, it is that identification followed by
the comparison `Γ(X, L) ⟶ RΓ(X, L)`. -/
@[reassoc]
lemma totalDirectImageCompDerivedGlobalSectionsIso_hom_app_fac
    (L : HomotopyCategory X.Modules (.up ℤ)) :
    (globalSectionsBaseFunctor R Y).rightDerivedFunctorUnith.app
        (((pushforward f).mapHomotopyCategory (.up ℤ)).obj L) ≫
      (derivedGlobalSections R Y).map ((pushforward f).rightDerivedFunctorUnith.app L) ≫
        (f.totalDirectImageCompDerivedGlobalSectionsIso R).hom.app (Qh.obj L) =
      Qh.map (((pushforward f).mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app L ≫
          (NatIso.mapHomotopyCategory (pushforwardCompGlobalSectionsBaseIso f) (.up ℤ)).hom.app
            L) ≫
        (globalSectionsBaseFunctor R X).rightDerivedFunctorUnith.app L := by
  have h := (pushforward f).comp_rightDerivedFunctorCompIso_hom_app
    (globalSectionsBaseFunctor R Y)
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction (pullbackPushforwardAdjunction f) I) L
  rw [← Functor.rightDerivedFunctorCompIsoOfAdjunction_eq _ _ (pullbackPushforwardAdjunction f)]
    at h
  rw [← cancel_epi (Qh.map (((pushforward f).mapHomotopyCategoryCompIso
    (Iso.refl (pushforward f ⋙ globalSectionsBaseFunctor R Y)) (.up ℤ)).inv.app L))]
  simp only [Functor.map_comp, Category.assoc, ← NatIso.comp_rightDerivedFunctor_hom_app,
    totalDirectImageCompDerivedGlobalSectionsIso_hom, NatTrans.comp_app]
  rw [← reassoc_of% h, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp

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
