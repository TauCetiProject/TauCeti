/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.KFlat
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedFunctor

/-!
# Derived pullback of module sheaves on ringed spaces

For a morphism of ringed spaces with underlying map `f : Y ⟶ X` and ring map `φ`,
`TauCeti.SheafOfModules.derivedPullback φ` is the left derived functor of pullback
on unbounded complexes. The comparison `derivedPullbackCounit` with termwise pullback
is an isomorphism on K-flat complexes (`derivedPullbackKFlatIso`).

Pullback preserves quasi-isomorphisms between K-flat complexes. This suffices even
when pullback is not exact.

## References

* [Stacks Project, Lemma 20.27.1](https://stacks.math.columbia.edu/tag/06YJ)
-/

public section

noncomputable section

universe u w₁ w₂

open CategoryTheory DerivedCategory TopologicalSpace
open SheafOfModules (pullback)

namespace TauCeti.SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} (ringCatSheaf 𝒪X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (ringCatSheaf 𝒪Y))]

omit [HasDerivedCategory (SheafOfModules.{u} (ringCatSheaf 𝒪X))] in
/-- Pullback on homotopy categories, followed by `DerivedCategory.Qh`, has a left derived functor
with respect to quasi-isomorphisms. -/
instance hasLeftDerivedFunctor_pullback_mapHomotopyCategory :
    ((pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ)) :=
  (pullback φ).hasLeftDerivedFunctor_mapHomotopyCategory_comp_Qh_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat φ)

/-- The derived pullback `Lf^* : D(𝒪_X) ⥤ D(𝒪_Y)` along a morphism of ringed spaces: the
left derived functor of the pullback of module sheaves, on unbounded complexes. -/
def derivedPullback :
    DerivedCategory (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringCatSheaf 𝒪Y)) :=
  ((pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerived Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ))

/-- The comparison `Lf^* K ⟶ f^* K` of the derived pullback with termwise pullback, natural in
complexes `K` up to homotopy. -/
def derivedPullbackCounit :
    Qh ⋙ derivedPullback φ ⟶ (pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh :=
  ((pullback φ).mapHomotopyCategory (.up ℤ) ⋙ Qh).totalLeftDerivedCounit Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ))

/-- The comparison with termwise pullback exhibits the left derived functor. -/
instance : (derivedPullback φ).IsLeftDerivedFunctor (derivedPullbackCounit φ)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringCatSheaf 𝒪X)) (.up ℤ)) := by
  dsimp only [derivedPullback, derivedPullbackCounit]
  infer_instance

/-- On a K-flat complex `P`, the comparison `Lf^* P ⟶ f^* P` is an isomorphism. -/
instance isIso_derivedPullbackCounit_app_quotient_obj
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ)
    [P.IsKFlat] :
    IsIso ((derivedPullbackCounit φ).app ((HomotopyCategory.quotient _ _).obj P)) :=
  Functor.isIso_app_quotient_obj_of_isKFlat
    (quasiIso_mapHomologicalComplex_pullback_of_isKFlat φ) _ P

/-- On a K-flat complex `P`, the derived pullback is the termwise pullback: `Lf^* P ≅ f^* P`. -/
def derivedPullbackKFlatIso
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) [P.IsKFlat] :
    (derivedPullback φ).obj (Q.obj P) ≅
      Q.obj (((pullback φ).mapHomologicalComplex (.up ℤ)).obj P) :=
  Functor.leftDerivedKFlatIso (quasiIso_mapHomologicalComplex_pullback_of_isKFlat φ)
    (derivedPullbackCounit φ) P

/-- The forward morphism of `derivedPullbackKFlatIso` is the comparison `Lf^* P ⟶ f^* P`, between
the identifications of `DerivedCategory.Q` with the quotient functor followed by
`DerivedCategory.Qh`. -/
@[simp]
lemma derivedPullbackKFlatIso_hom
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) [P.IsKFlat] :
    (derivedPullbackKFlatIso φ P).hom =
      (derivedPullback φ).map ((quotientCompQhIso _).inv.app P) ≫
        (derivedPullbackCounit φ).app ((HomotopyCategory.quotient _ _).obj P) ≫
        Qh.map (((pullback φ).mapHomotopyCategoryFactors (.up ℤ)).inv.app P) ≫
        (quotientCompQhIso _).hom.app (((pullback φ).mapHomologicalComplex (.up ℤ)).obj P) :=
  Functor.leftDerivedKFlatIso_hom _ _ P

/-- The inverse morphism of `derivedPullbackKFlatIso` is the inverse of the comparison
`Lf^* P ⟶ f^* P`, between the identifications of `DerivedCategory.Q` with the quotient functor
followed by `DerivedCategory.Qh`. -/
@[simp]
lemma derivedPullbackKFlatIso_inv
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ) [P.IsKFlat] :
    (derivedPullbackKFlatIso φ P).inv =
      (quotientCompQhIso _).inv.app (((pullback φ).mapHomologicalComplex (.up ℤ)).obj P) ≫
        Qh.map (((pullback φ).mapHomotopyCategoryFactors (.up ℤ)).hom.app P) ≫
        inv ((derivedPullbackCounit φ).app ((HomotopyCategory.quotient _ _).obj P)) ≫
        (derivedPullback φ).map ((quotientCompQhIso _).hom.app P) :=
  Functor.leftDerivedKFlatIso_inv _ _ P

/-- The isomorphisms `Lf^* P ≅ f^* P` on K-flat complexes are natural: for a morphism
`g : P ⟶ P'` of K-flat complexes, `Lf^*` acts on `Q.map g` as `f^*` acts termwise on `g`. -/
@[reassoc]
lemma derivedPullbackKFlatIso_hom_naturality
    {P P' : CochainComplex (SheafOfModules.{u} (ringCatSheaf 𝒪X)) ℤ} [P.IsKFlat]
    [P'.IsKFlat] (g : P ⟶ P') :
    (derivedPullback φ).map (Q.map g) ≫ (derivedPullbackKFlatIso φ P').hom =
      (derivedPullbackKFlatIso φ P).hom ≫
        Q.map (((pullback φ).mapHomologicalComplex (.up ℤ)).map g) :=
  Functor.leftDerivedKFlatIso_hom_naturality _ _ g

end TauCeti.SheafOfModules
