/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.DerivedTensor

/-!
# Checks for the affine derived tensor comparison

The isomorphism `K~ ⊗ᴸ L~ ≅ (K ⊗ᴸ L)~` on `D(𝒪_{Spec R})` is natural in both unbounded objects, is
given by the formula for the free cellular resolutions of two complexes, and is compatible with the
units. It shows that the derived tensor product of two objects in the image of `D(R)` has
quasi-coherent cohomology.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry CochainComplex
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe w₁ w₂ u

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w₁} (ModuleCat.{u} R)]
  [HasDerivedCategory.{w₂} (Spec R).Modules]

-- Naturality in both objects.
example {X X' Y Y' : DerivedCategory (ModuleCat.{u} R)} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI F := (tilde.functor R).mapDerivedCategory
    ((derivedTensor _).map (F.map f)).app (F.obj Y) ≫ ((derivedTensor _).obj _).map (F.map g) ≫
        ((tildeDerivedTensorIso R).hom.app X').app Y' =
      ((tildeDerivedTensorIso R).hom.app X).app Y ≫
        F.map (((derivedTensor _).map f).app Y ≫ ((derivedTensor _).obj X').map g) := by
  have h₁ := congr(($((tildeDerivedTensorIso R).hom.naturality f)).app Y)
  have h₂ := ((tildeDerivedTensorIso R).hom.app X').naturality g
  rw [Functor.map_comp]
  exact (congr(_ ≫ $h₂)).trans (((Category.assoc _ _ _).symm.trans congr($h₁ ≫ _)).trans
    (Category.assoc _ _ _))

-- The formula on a pair represented by the two free cellular resolutions.
example (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    letI F := tilde.functor R
    letI P := kFlatResolutionFunctor (forget (ModuleCat.{u} R) ⋙ ModuleCat.free R)
      (ModuleCat.adj R).counit
    ((tildeDerivedTensorIso R).hom.app (DerivedCategory.Q.obj (P.obj K))).app
        (DerivedCategory.Q.obj (P.obj L)) =
      ((derivedTensor _).map (F.mapDerivedCategoryFactors.hom.app (P.obj K))).app _ ≫
        ((derivedTensor _).obj _).map (F.mapDerivedCategoryFactors.hom.app (P.obj L)) ≫
        (derivedTensorKFlatLeftIso ((F.mapHomologicalComplex (.up ℤ)).obj (P.obj K))
          ((F.mapHomologicalComplex (.up ℤ)).obj (P.obj L))).hom ≫
        DerivedCategory.Q.map (F.mapCochainTensorIso (P.obj K) (P.obj L)).hom ≫
        F.mapDerivedCategoryFactors.inv.app (P.obj K ⊗ P.obj L) ≫
        F.mapDerivedCategory.map (derivedTensorKFlatLeftIso (P.obj K) (P.obj L)).inv :=
  tildeDerivedTensorIso_hom_app_app_kFlatResolutionFunctor R K _

-- On the unit pair the isomorphism is determined by the unitors.
example :
    letI F := (tilde.functor R).mapDerivedCategory
    letI I := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (𝟙_ _)
    ((derivedTensor _).map (tilde.functor R).mapDerivedUnitIso.hom).app (F.obj I) ≫
        ((tildeDerivedTensorIso R).hom.app I).app I ≫
        F.map ((derivedTensorLeftUnitor _).hom.app I) =
      (derivedTensorLeftUnitor _).hom.app (F.obj I) :=
  tildeDerivedTensorIso_left_unitality R _

-- The derived tensor product of two objects in the image of `D(R)` is in `D_QCoh`.
example (X Y : DerivedCategory (ModuleCat.{u} R)) :
    DQCoh (Spec R) (((derivedTensor _).obj ((tilde.functor R).mapDerivedCategory.obj X)).obj
      ((tilde.functor R).mapDerivedCategory.obj Y)) :=
  (DQCoh (Spec R)).prop_of_iso (((tildeDerivedTensorIso R).app X).app Y).symm
    (DQCoh.mapDerivedCategory_tildeFunctor_obj R _)
