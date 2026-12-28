/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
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

/-- A lift of the geometric point to an étale neighbourhood induces a morphism
from the identity neighbourhood of the fibre to the iterated base change.
The construction uses only commutativity of the square. -/
def geometricFiberToEtale (V : Y.Etale) (v : (pointSmallEtale y).fiber.obj V) :
    Etale.mk (𝟙 Z) ⟶ q.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj V) := by
  let a : Z ⟶ (f.smallEtaleBaseChange.obj V).left :=
    pullback.lift (p ≫ v.left) q
      ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (Over.w v)).trans w))
  have ha : a ≫ (f.smallEtaleBaseChange.obj V).hom = (𝟙 Z) ≫ q :=
    (pullback.lift_snd _ _ _).trans (Category.id_comp q).symm
  exact MorphismProperty.Over.homMk (pullback.lift a (𝟙 Z) ha) (pullback.lift_snd _ _ _)

/-- The fibre map to the iterated base change projects to the given lift of the geometric point. -/
@[reassoc (attr := simp)]
theorem geometricFiberToEtale_left_fst_fst (V : Y.Etale)
    (v : (pointSmallEtale y).fiber.obj V) :
    dsimp% (f.geometricFiberToEtale y w V v).left ≫
        pullback.fst (f.smallEtaleBaseChange.obj V).hom q ≫ pullback.fst V.hom f =
      p ≫ v.left := by
  unfold geometricFiberToEtale
  -- The left component of the over-category morphism is the iterated pullback lift.
  exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- The fibre maps commute with maps of pointed neighbourhoods. -/
@[reassoc]
theorem geometricFiberToEtale_comp {U V : Y.Etale} (i : U ⟶ V)
    (v : (pointSmallEtale y).fiber.obj U) :
    f.geometricFiberToEtale y w U v ≫ q.smallEtaleBaseChange.map (f.smallEtaleBaseChange.map i) =
      f.geometricFiberToEtale y w V ((pointSmallEtale y).fiber.map i v) := by
  apply q.smallEtaleBaseChange_comp_hom_ext f
  let a := f.geometricFiberToEtale y w U v
  let i' := f.smallEtaleBaseChange.map i
  -- Compare the projections to the neighbourhood on the base.
  calc
    (a ≫ q.smallEtaleBaseChange.map i').left ≫
        pullback.fst (f.smallEtaleBaseChange.obj V).hom q ≫ pullback.fst V.hom f =
      a.left ≫ (q.smallEtaleBaseChange.map i').left ≫
        pullback.fst (f.smallEtaleBaseChange.obj V).hom q ≫ pullback.fst V.hom f :=
      Category.assoc _ _ _
    _ = a.left ≫ pullback.fst (f.smallEtaleBaseChange.obj U).hom q ≫
        i'.left ≫ pullback.fst V.hom f :=
      congrArg (a.left ≫ ·) ((reassoc_of% (q.smallEtaleBaseChange_map_left_fst i')) _)
    _ = a.left ≫ pullback.fst (f.smallEtaleBaseChange.obj U).hom q ≫
        pullback.fst U.hom f ≫ i.left :=
      congrArg (fun k ↦ a.left ≫ pullback.fst (f.smallEtaleBaseChange.obj U).hom q ≫ k)
        (f.smallEtaleBaseChange_map_left_fst i)
    _ = p ≫ v.left ≫ i.left := f.geometricFiberToEtale_left_fst_fst_assoc y w U v i.left
    _ = _ := (f.geometricFiberToEtale_left_fst_fst y w V ((pointSmallEtale y).fiber.map i v)).symm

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
higher direct image computes the cohomology of the source. -/
def smallEtaleHigherDirectImageLocalClosedPointStalkIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    R.localClosedPointEtalePoint.sheafFiber.obj
        ((f.smallEtaleBaseChange.sheafHigherDirectImage AddCommGrpCat.{u}
          (smallEtaleTopology (Spec R)) X.smallEtaleTopology n).obj F) ≅
      AddCommGrpCat.of (Sheaf.H F n) :=
  (R.localClosedPointEtalePoint.sheafHigherDirectImageFiberIso (K := smallEtaleTopology X)
    f.smallEtaleBaseChange n).app F ≪≫
    ((R.localClosedPointPresheafFiberIso AddCommGrpCat.{u}).app
      (f.smallEtaleBaseChange.op ⋙ F.cohomologyPresheaf n)).symm ≪≫
    (F.cohomologyPresheaf n).mapIso f.smallEtaleBaseChangeObjIdIso.symm.op ≪≫
    F.cohomologyPresheafObjIsoH n (Etale.mkIdTerminal X)

end CommRingCat
