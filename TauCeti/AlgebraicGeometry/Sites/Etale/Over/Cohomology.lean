/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Sheafify
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Over

/-!
# Cohomology on a localized small étale site

Let `F` be an abelian sheaf on the small étale site of `X` and let `V : X.Etale`.
In every degree `cohomologyPresheafFunctorIsoSmallEtaleMap` identifies the restriction of
the cohomology presheaf of `F` with the cohomology presheaf of its restriction to `V.left`.
In particular, the comparison commutes with restriction along maps over `V.left`.

For every `W : V.left.Etale`, `cohomologyPresheafObjIsoSmallEtaleMap` identifies cohomology
at the composite `W.hom ≫ V.hom` with cohomology at `W` of the restriction of `F` to the
small étale site of `V.left`. This is the component at `F` of the natural isomorphism
`cohomologyPresheafEvaluationIsoSmallEtaleMap` in each degree.

The formula on classes passes through the object of `Over V` corresponding to `W` under
the slice equivalence. Taking `W` to be the identity of `V.left` gives the comparison
at `V` itself (`cohomologyPresheafEvaluationIsoSmallEtaleMapObjId`).
-/

public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Etale

universe u

variable {X : Scheme.{u}} (V : X.Etale)
  (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ)
  (W : V.left.Etale)

/-- Restriction along an étale map commutes with forming the cohomology presheaf,
naturally in the coefficient sheaf. -/
def cohomologyPresheafFunctorIsoSmallEtaleMap :
    Sheaf.cohomologyPresheafFunctor (smallEtaleTopology X) n ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj V.hom.smallEtaleMap.op ≅
      V.hom.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u}
          (smallEtaleTopology V.left) (smallEtaleTopology X) ⋙
        Sheaf.cohomologyPresheafFunctor (smallEtaleTopology V.left) n :=
  -- Factor the indexing functor through the slice, then transport the restricted sheaf.
  Functor.isoWhiskerLeft (Sheaf.cohomologyPresheafFunctor (smallEtaleTopology X) n)
    ((Functor.whiskeringLeft _ _ _).mapIso
      (NatIso.op V.iteratedSliceEquivInverseCompForgetIso) ≪≫
      Functor.whiskeringLeftObjCompIso V.iteratedSliceEquiv.inverse.op (Over.forget V).op) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((smallEtaleTopology X).cohomologyPresheafFunctorOverIso V n)
      ((Functor.whiskeringLeft _ _ _).obj V.iteratedSliceEquiv.inverse.op) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((smallEtaleTopology X).overPullback AddCommGrpCat.{u} V)
      (((smallEtaleTopology X).over V).cohomologyPresheafFunctorIsoSheafCongr
        (smallEtaleTopology V.left) V.iteratedSliceEquiv n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (V.overPullbackCompOverSheafEquivIso AddCommGrpCat.{u})
      (Sheaf.cohomologyPresheafFunctor (smallEtaleTopology V.left) n)

/-- Restriction along `V.hom` identifies cohomology at `W.hom ≫ V.hom` with cohomology
at `W`, naturally in the coefficient sheaf. -/
def cohomologyPresheafEvaluationIsoSmallEtaleMap :
    Sheaf.cohomologyPresheafFunctor (smallEtaleTopology X) n ⋙
        (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj
          (op (V.hom.smallEtaleMap.obj W)) ≅
      V.hom.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u}
          (smallEtaleTopology V.left) (smallEtaleTopology X) ⋙
        Sheaf.cohomologyPresheafFunctor (smallEtaleTopology V.left) n ⋙
          (CategoryTheory.evaluation V.left.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op W) :=
  Functor.isoWhiskerRight (V.cohomologyPresheafFunctorIsoSmallEtaleMap n)
    ((CategoryTheory.evaluation _ _).obj (op W))

/-- The comparison at `W` for the coefficient sheaf `F`. -/
def cohomologyPresheafObjIsoSmallEtaleMap :
    F.H' n (V.hom.smallEtaleMap.obj W) ≅
      ((V.hom.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u}
        (smallEtaleTopology V.left) (smallEtaleTopology X)).obj F).H' n W :=
  (V.cohomologyPresheafEvaluationIsoSmallEtaleMap n W).app F

/-- The component of the evaluated comparison at `F` is the comparison for the sheaf `F`. -/
@[simp]
lemma cohomologyPresheafEvaluationIsoSmallEtaleMap_app :
    (V.cohomologyPresheafEvaluationIsoSmallEtaleMap n W).app F =
      V.cohomologyPresheafObjIsoSmallEtaleMap F n W :=
  (rfl)

/-- The forward map of the evaluated comparison at `F` is that of the comparison for `F`. -/
@[simp]
lemma cohomologyPresheafEvaluationIsoSmallEtaleMap_hom_app :
    (V.cohomologyPresheafEvaluationIsoSmallEtaleMap n W).hom.app F =
      (V.cohomologyPresheafObjIsoSmallEtaleMap F n W).hom :=
  (rfl)

/-- The inverse map of the evaluated comparison at `F` is that of the comparison for `F`. -/
@[simp]
lemma cohomologyPresheafEvaluationIsoSmallEtaleMap_inv_app :
    (V.cohomologyPresheafEvaluationIsoSmallEtaleMap n W).inv.app F =
      (V.cohomologyPresheafObjIsoSmallEtaleMap F n W).inv :=
  (rfl)

/-- The components of the comparison of cohomology presheaves are the comparisons at `F`
and `W`, which therefore commute with restriction in `W`. -/
@[simp]
lemma cohomologyPresheafFunctorIsoSmallEtaleMap_app_app :
    ((V.cohomologyPresheafFunctorIsoSmallEtaleMap n).app F).app (op W) =
      V.cohomologyPresheafObjIsoSmallEtaleMap F n W :=
  (rfl)

/-- The forward components of the comparison of cohomology presheaves. -/
@[simp]
lemma cohomologyPresheafFunctorIsoSmallEtaleMap_hom_app_app :
    ((V.cohomologyPresheafFunctorIsoSmallEtaleMap n).hom.app F).app (op W) =
      (V.cohomologyPresheafObjIsoSmallEtaleMap F n W).hom :=
  (rfl)

/-- The inverse components of the comparison of cohomology presheaves. -/
@[simp]
lemma cohomologyPresheafFunctorIsoSmallEtaleMap_inv_app_app :
    ((V.cohomologyPresheafFunctorIsoSmallEtaleMap n).inv.app F).app (op W) =
      (V.cohomologyPresheafObjIsoSmallEtaleMap F n W).inv :=
  (rfl)

/-- Localization sends a class through the over-site and site-equivalence comparisons,
then identifies the transported coefficients with the restriction along the étale map. -/
lemma cohomologyPresheafObjIsoSmallEtaleMap_hom_apply
    (x : F.H' n (V.hom.smallEtaleMap.obj W)) :
    (V.cohomologyPresheafObjIsoSmallEtaleMap F n W).hom x =
      (((Sheaf.cohomologyPresheafFunctor (smallEtaleTopology V.left) n).mapIso
        (V.overSheafEquivObjOverIso _ F)).app (op W)).hom
        ((((smallEtaleTopology X).over V).cohomologyPresheafObjIsoSheafCongr
          (smallEtaleTopology V.left) V.iteratedSliceEquiv (F.over V) n W).inv
          (((((smallEtaleTopology X).cohomologyPresheafFunctorOverIso V n).app F).app
              (op (V.iteratedSliceEquiv.inverse.obj W))).hom
            (((F.cohomologyPresheaf n).mapIso
              (V.iteratedSliceEquivInverseCompForgetIso.app W).op).hom x))) := by
  simp only [cohomologyPresheafObjIsoSmallEtaleMap, cohomologyPresheafEvaluationIsoSmallEtaleMap,
    cohomologyPresheafFunctorIsoSmallEtaleMap, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, CategoryTheory.evaluation_obj_map, Functor.whiskeringLeft_obj_map,
    Functor.whiskeringLeft_map_app_app, NatIso.op_hom, NatTrans.op_app, Iso.op_hom,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskeringLeftObjCompIso_hom_app_app, Category.id_comp,
    overSheafEquivObjOverIso,
    ← GrothendieckTopology.cohomologyPresheafFunctorIsoSheafCongr_app_app]
  -- F.over V abbreviates restriction along Over.forget V.
  rfl

/-- Cohomology at `V` agrees naturally with cohomology of the restriction at the
terminal object of the small étale site of `V.left`. -/
def cohomologyPresheafEvaluationIsoSmallEtaleMapObjId :
    Sheaf.cohomologyPresheafFunctor (smallEtaleTopology X) n ⋙
        (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op V) ≅
      V.hom.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u}
          (smallEtaleTopology V.left) (smallEtaleTopology X) ⋙
        Sheaf.cohomologyPresheafFunctor (smallEtaleTopology V.left) n ⋙
          (CategoryTheory.evaluation V.left.Etaleᵒᵖ AddCommGrpCat.{u}).obj
            (op (Etale.mk (𝟙 V.left))) :=
  Functor.isoWhiskerLeft (Sheaf.cohomologyPresheafFunctor (smallEtaleTopology X) n)
    ((CategoryTheory.evaluation _ _).mapIso V.hom.smallEtaleMapObjIdIso.op) ≪≫
    V.cohomologyPresheafEvaluationIsoSmallEtaleMap n (Etale.mk (𝟙 V.left))

/-- The comparison at the terminal object first identifies `V` with its image, then uses the
comparison at that object. -/
lemma cohomologyPresheafEvaluationIsoSmallEtaleMapObjId_def :
    V.cohomologyPresheafEvaluationIsoSmallEtaleMapObjId n =
      Functor.isoWhiskerLeft (Sheaf.cohomologyPresheafFunctor (smallEtaleTopology X) n)
        ((CategoryTheory.evaluation _ _).mapIso V.hom.smallEtaleMapObjIdIso.op) ≪≫
        V.cohomologyPresheafEvaluationIsoSmallEtaleMap n (Etale.mk (𝟙 V.left)) :=
  (rfl)

end AlgebraicGeometry.Scheme.Etale
