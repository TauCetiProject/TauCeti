/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Complex
public import TauCeti.Topology.Category.TopPair.CWPair

/-!
# The CW pair of a pointed CW complex

The functor `CWPair.pointed` sends a pointed CW complex `X` to the CW pair `(X, *)`. Its subspace is
the point, `CWPair.basepointι : (*, ∅) ⟶ (X, ∅)` is the inclusion of the basepoint, and
`CWPair.ambientToPoint` is a retraction of it (`CWPair.basepointι_comp_ambientToPoint`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TopPair

open TauCeti

/-- The pair `(X, *)` of a pointed CW complex is a CW pair. -/
lemma isCWPair_toTopPair {X : BasedTopologicalSpace.{u}} (h : BasedTopologicalSpace.isPointedCW X) :
    isCWPair (BasedTopologicalSpace.toTopPair.obj X) := by
  obtain ⟨h₁, h₂, hX⟩ := (BasedTopologicalSpace.isPointedCW_iff X).1 h
  exact (isCWPair_iff _).2 ⟨h₁, h₂, singletonSubcomplex (X := X.carrier) hX,
    (coe_singletonSubcomplex (X := X.carrier) hX).trans (range_const (ι := PUnit)).symm⟩

end TopPair

namespace TauCeti

namespace CWPair

open TopPair

/-- The functor `X ↦ (X, *)` from pointed CW complexes and based maps to CW pairs. The body is
exposed: the types of the maps below use its values on objects. -/
@[expose] def pointed : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory ⥤ CWPair.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ BasedTopologicalSpace.toTopPair)
    fun X ↦ isCWPair_toTopPair X.property

@[simp]
lemma pointed_obj_obj (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (pointed.obj X).obj = BasedTopologicalSpace.toTopPair.obj X.obj := rfl

@[simp]
lemma pointed_map_hom {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory} (f : X ⟶ Y) :
    (pointed.map f).hom = BasedTopologicalSpace.toTopPair.map f.hom := rfl

/-- The subspace of the pair `(X, *)` is a point. -/
@[simp]
lemma subspace_obj_pointed_obj (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    subspace.obj (pointed.obj X) = point := rfl

/-- The inclusion `(*, ∅) ⟶ (X, ∅)` of the basepoint of a pointed CW complex. -/
def basepointι (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    point ⟶ ambient.obj (pointed.obj X) :=
  ObjectProperty.homMk (incl.map (TopCat.ofHom (ContinuousMap.const _ X.obj.basepoint)))

@[simp]
lemma basepointι_hom (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (basepointι X).hom =
      incl.map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} X.obj.basepoint)) := (rfl)

/-- The inclusion of the basepoint is the inclusion of the subspace of the pair `(X, *)`. The
pair `subspace.obj (pointed.obj X)` is `point` by definition, since the subspace of
`BasedTopologicalSpace.toTopPair.obj X` is `PUnit`; the statement uses this. -/
@[simp]
lemma subspaceι_app_pointed (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    subspaceι.app (pointed.obj X) = basepointι X :=
  ObjectProperty.hom_ext _ ((subspaceι_app_hom _).trans (basepointι_hom X).symm)

/-- A based map is the identity on the basepoint. As in `subspaceι_app_pointed`, the subspace of
the pair `(X, *)` is `point` by definition. -/
@[simp]
lemma subspace_map_pointed_map {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
    (f : X ⟶ Y) : subspace.map (pointed.map f) = 𝟙 point :=
  ObjectProperty.hom_ext _ <|
    (congrArg incl.map (TopCat.isTerminalPUnit.hom_ext _ _)).trans (incl.map_id _)

/-- The inclusion of the basepoint is natural in based maps. -/
@[reassoc (attr := simp)]
lemma basepointι_comp_ambient_map {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
    (f : X ⟶ Y) : basepointι X ≫ ambient.map (pointed.map f) = basepointι Y :=
  (congrArg (· ≫ ambient.map (pointed.map f)) (subspaceι_app_pointed X)).symm.trans <|
    (subspaceι.naturality (pointed.map f)).symm.trans <|
      (congrArg₂ (· ≫ ·) (subspace_map_pointed_map f) (subspaceι_app_pointed Y)).trans <|
        Category.id_comp _

@[reassoc (attr := simp)]
lemma basepointι_comp_ambientToPoint (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    basepointι X ≫ ambientToPoint (pointed.obj X) = 𝟙 point :=
  ObjectProperty.hom_ext _ <| (congrArg ((basepointι X).hom ≫ ·) (ambientToPoint_hom _)).trans <|
    (incl.map_comp _ _).symm.trans <|
      (congrArg incl.map (TopCat.isTerminalPUnit.hom_ext _ _)).trans (incl.map_id _)

end CWPair

end TauCeti
