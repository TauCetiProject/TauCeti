/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.PointLift
public import TauCeti.AlgebraicGeometry.Sites.Etale.StrictlyHenselian
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage.Stalk
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# The geometric-fibre comparison for small étale higher direct images

For an abelian étale sheaf on a scheme over a base, the stalk of its higher
direct image at a geometric point maps to the cohomology of the geometric fibre.
A class over a pointed étale neighbourhood maps by pullback along the lift of
the geometric fibre to the base change of that neighbourhood. The comparison
works in every degree and for arbitrary abelian sheaves.

Over a strictly henselian local base the geometric closed-point stalk of the
higher direct image is already the cohomology of the source.

See the Stacks Project, Sections 59.53 (Tag 03Q7) and 59.91 (Tag 095S).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y) {p : Z ⟶ Spec (.of Ω)} {q : Z ⟶ X} (w : p ≫ y = q ≫ f)

variable (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ)

/-- Pullback from pointed neighbourhoods, descended to the fibre of the cohomology presheaf. -/
private def geometricFiberCohomologyMapAux :
    (pointSmallEtale y).presheafFiber.obj (f.smallEtaleBaseChange.op ⋙ F.cohomologyPresheaf n) ⟶
      (Sheaf.functorH (smallEtaleTopology Z) n).obj
        ((q.smallEtalePullback AddCommGrpCat.{u}).obj F) :=
  (pointSmallEtale y).presheafFiberDesc (fun V v ↦
    Sheaf.H'.pullback (q.smallEtalePullback AddCommGrpCat.{u})
      (q.smallEtaleBaseChange.freeYonedaSheafToSheafPullback _ _) F n
      (f.geometricFiberToEtale y w V v)) (by
    intro U V i v
    exact (Sheaf.H'.map_comp_pullback _ _ F n _ _).trans
      (congrArg _ (f.geometricFiberToEtale_comp y w i v))) ≫
    (((q.smallEtalePullback AddCommGrpCat.{u}).obj F).cohomologyPresheafObjIsoH n
      (Etale.mkIdTerminal Z)).hom

@[reassoc]
private theorem toPresheafFiber_geometricFiberCohomologyMapAux (V : Y.Etale)
    (v : (pointSmallEtale y).fiber.obj V) :
    (pointSmallEtale y).toPresheafFiber V v
        (f.smallEtaleBaseChange.op ⋙ F.cohomologyPresheaf n) ≫
      f.geometricFiberCohomologyMapAux y w F n =
      Sheaf.H'.pullback (q.smallEtalePullback AddCommGrpCat.{u})
        (q.smallEtaleBaseChange.freeYonedaSheafToSheafPullback _ _) F n
        (f.geometricFiberToEtale y w V v) ≫
        (((q.smallEtalePullback AddCommGrpCat.{u}).obj F).cohomologyPresheafObjIsoH n
          (Etale.mkIdTerminal Z)).hom := by
  unfold geometricFiberCohomologyMapAux
  exact (pointSmallEtale y).toPresheafFiber_presheafFiberDesc_assoc _ _ V v _

/-- The comparison from the geometric stalk of the higher direct image to the cohomology
of the pullback. For a Cartesian square this is the map to cohomology of the geometric fibre. -/
def geometricFiberCohomologyMap :
    (pointSmallEtale y).sheafFiber.obj
        ((f.smallEtaleBaseChange.sheafHigherDirectImage AddCommGrpCat.{u}
          (smallEtaleTopology Y) (smallEtaleTopology X) n).obj F) ⟶
      (Sheaf.functorH (smallEtaleTopology Z) n).obj
        ((q.smallEtalePullback AddCommGrpCat.{u}).obj F) :=
  ((pointSmallEtale y).sheafHigherDirectImageFiberIso (K := smallEtaleTopology X)
      f.smallEtaleBaseChange n).hom.app F ≫
    f.geometricFiberCohomologyMapAux y w F n

/-- The image of a germ under the stalk comparison is pullback along its lift to the
iterated base change of the neighbourhood. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_geometricFiberCohomologyMap (V : Y.Etale)
    (v : (pointSmallEtale y).fiber.obj V) :
    (pointSmallEtale y).toPresheafFiber V v
        (f.smallEtaleBaseChange.op ⋙ F.cohomologyPresheaf n) ≫
      ((pointSmallEtale y).sheafHigherDirectImageFiberIso (K := smallEtaleTopology X)
        f.smallEtaleBaseChange n).inv.app F ≫
      f.geometricFiberCohomologyMap y w F n =
      Sheaf.H'.pullback (q.smallEtalePullback AddCommGrpCat.{u})
        (q.smallEtaleBaseChange.freeYonedaSheafToSheafPullback _ _) F n
        (f.geometricFiberToEtale y w V v) ≫
        (((q.smallEtalePullback AddCommGrpCat.{u}).obj F).cohomologyPresheafObjIsoH n
          (Etale.mkIdTerminal Z)).hom := by
  rw [geometricFiberCohomologyMap, Iso.inv_hom_id_app_assoc]
  exact f.toPresheafFiber_geometricFiberCohomologyMapAux y w F n V v

/-- The geometric-stalk comparison commutes with maps of coefficient sheaves. -/
@[reassoc]
theorem geometricFiberCohomologyMap_naturality
    {F G : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    (pointSmallEtale y).sheafFiber.map
        ((f.smallEtaleBaseChange.sheafHigherDirectImage AddCommGrpCat.{u}
          (smallEtaleTopology Y) (smallEtaleTopology X) n).map φ) ≫
      f.geometricFiberCohomologyMap y w G n =
    f.geometricFiberCohomologyMap y w F n ≫
      (Sheaf.functorH (smallEtaleTopology Z) n).map
        ((q.smallEtalePullback AddCommGrpCat.{u}).map φ) := by
  let e := (pointSmallEtale y).sheafHigherDirectImageFiberIso (K := smallEtaleTopology X)
      f.smallEtaleBaseChange n
  simp only [geometricFiberCohomologyMap, Category.assoc]
  erw [e.hom.naturality_assoc φ]
  refine congrArg (e.hom.app F ≫ ·) ((pointSmallEtale y).presheafFiber_hom_ext fun V v ↦ ?_)
  simp only [Functor.comp_map]
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    toPresheafFiber_geometricFiberCohomologyMapAux,
    toPresheafFiber_geometricFiberCohomologyMapAux_assoc, Sheaf.H'.pullback_naturality_assoc,
    (Sheaf.cohomologyPresheafEvaluationIsoFunctorH
      (smallEtaleTopology Z) n (Etale.mkIdTerminal Z)).hom.naturality]
  exact (Category.assoc _ _ _).symm

end AlgebraicGeometry.Scheme.Hom

namespace CommRingCat

open AlgebraicGeometry Scheme

variable (R : CommRingCat.{u}) [TauCeti.IsStrictlyHenselianLocalRing R]
  {X : Scheme.{u}} (f : X ⟶ Spec R)

/-- Over a strictly henselian local base, the geometric closed-point stalk of the
higher direct image computes the cohomology of the source, naturally in the coefficient sheaf. -/
def smallEtaleHigherDirectImageLocalClosedPointStalkIso (n : ℕ) :
    f.smallEtaleBaseChange.sheafHigherDirectImage AddCommGrpCat.{u}
        (smallEtaleTopology (Spec R)) X.smallEtaleTopology n ⋙
      R.localClosedPointEtalePoint.sheafFiber ≅
    Sheaf.functorH X.smallEtaleTopology n :=
  let P := Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.smallEtaleBaseChange.op
  let e : P ⋙ W ⋙ (CategoryTheory.evaluation (Spec R).Etaleᵒᵖ AddCommGrpCat.{u}).obj
      (op (Etale.mk (𝟙 (Spec R)))) ≅
        P ⋙ (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj
          (op (Etale.mk (𝟙 X))) :=
    Functor.isoWhiskerLeft P
      ((CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).mapIso
        f.smallEtaleBaseChangeObjIdIso.symm.op)
  (R.localClosedPointEtalePoint.sheafHigherDirectImageFiberIso (K := smallEtaleTopology X)
    f.smallEtaleBaseChange n) ≪≫
    Functor.isoWhiskerLeft P
      (Functor.isoWhiskerLeft W (R.localClosedPointPresheafFiberIso AddCommGrpCat.{u}).symm) ≪≫
    e ≪≫ Sheaf.cohomologyPresheafEvaluationIsoFunctorH X.smallEtaleTopology n (Etale.mkIdTerminal X)

/-- The inverse comparison sends cohomology to the germ in the identity neighbourhood
after transport along the canonical identification of its base change. -/
@[reassoc]
theorem smallEtaleHigherDirectImageLocalClosedPointStalkIso_inv_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    (R.smallEtaleHigherDirectImageLocalClosedPointStalkIso f n).inv.app F =
      (F.cohomologyPresheafObjIsoH n (Etale.mkIdTerminal X)).inv ≫
        (F.cohomologyPresheaf n).map f.smallEtaleBaseChangeObjIdIso.hom.op ≫
        R.localClosedPointEtalePoint.toPresheafFiber (Etale.mk (𝟙 (Spec R)))
          (R.localClosedPointFiber) (f.smallEtaleBaseChange.op ⋙ F.cohomologyPresheaf n) ≫
        (R.localClosedPointEtalePoint.sheafHigherDirectImageFiberIso (K := X.smallEtaleTopology)
          f.smallEtaleBaseChange n).inv.app F := by
  simp only [smallEtaleHigherDirectImageLocalClosedPointStalkIso, Iso.trans_inv,
    NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Iso.symm_inv,
    Functor.mapIso_inv, Iso.op_inv, Category.assoc, localClosedPointPresheafFiberIso_hom_app]
  rfl

attribute [simp] smallEtaleHigherDirectImageLocalClosedPointStalkIso_inv_app_assoc

end CommRingCat
