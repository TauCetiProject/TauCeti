/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Opposites
import all Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit

/-!
# Colimits weighted by functors to types

A type-valued weight on a category indexes the colimit of a presheaf by the
opposite of its category of elements. The construction is functorial in the weight.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Functor.Elements

universe w

section WeightedColimits

variable {C : Type*} [Category* C] {A : Type*} [Category* A]
  (P : Cᵒᵖ ⥤ A) [∀ W : C ⥤ Type w, HasColimit ((π W).op ⋙ P)]

private instance hasWeightedLimitRightOp (W : C ⥤ Type w) :
    HasWeightedLimit W P.rightOp :=
  inferInstanceAs (HasLimit (((π W).op ⋙ P).rightOp))

private noncomputable def weightedLimRightOpIso (W : C ⥤ Type w) :
    W.weightedLimObjObj P.rightOp ≅ op (colimit ((π W).op ⋙ P)) :=
  limitRightOpIsoOpColimit ((π W).op ⋙ P)

private theorem weightedLimRightOpIso_hom_comp_ι (W : C ⥤ Type w) (a : W.Elementsᵒᵖ) :
    (weightedLimRightOpIso P W).hom ≫ (colimit.ι ((π W).op ⋙ P) a).op =
      W.weightedLimObjObjπ P.rightOp a.unop.val :=
  limitRightOpIsoOpColimit_hom_comp_ι ((π W).op ⋙ P) a

private theorem weightedLimRightOpIso_inv_comp_π (W : C ⥤ Type w) (a : W.Elementsᵒᵖ) :
    (weightedLimRightOpIso P W).inv ≫ W.weightedLimObjObjπ P.rightOp a.unop.val =
      (colimit.ι ((π W).op ⋙ P) a).op :=
  limitRightOpIsoOpColimit_inv_comp_π ((π W).op ⋙ P) a.unop

private noncomputable def chosenWeightedColimits : (C ⥤ Type w) ⥤ A :=
  (opOp _ ⋙ P.rightOp.weightedLimFlipObj.leftOp).copyObj
    (fun W ↦ colimit ((π W).op ⋙ P)) (fun W ↦ (weightedLimRightOpIso P W).symm.unop)

/-- A map of weights induces the colimit map dual to Mathlib's weighted limit map. -/
noncomputable def colimitWithWeightMap {W W' : C ⥤ Type w} (f : W ⟶ W') :
    colimit ((π W).op ⋙ P) ⟶ colimit ((π W').op ⋙ P) :=
  (chosenWeightedColimits P).map f

private theorem ι_colimitWithWeightMap {W W' : C ⥤ Type w} (f : W ⟶ W')
    (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ colimitWithWeightMap P f =
      colimit.ι ((π W').op ⋙ P) (f.mapElements.op.obj a) := by
  apply Quiver.Hom.op_inj
  rw [op_comp]
  -- Taking opposites of the transported map gives the two comparison isomorphisms
  -- around Mathlib's contravariant map of weighted limits.
  unfold colimitWithWeightMap chosenWeightedColimits
  simp only [Functor.copyObj, Functor.comp_map, op_comp, Category.assoc]
  simp only [Iso.unop_hom, Iso.unop_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.leftOp_map, opOp_map, Functor.weightedLimFlipObj_map, Quiver.Hom.unop_op,
    Quiver.Hom.op_unop]
  rw [weightedLimRightOpIso_hom_comp_ι, Functor.weightedLimObjObjMap_π f P.rightOp a.unop.val]
  exact weightedLimRightOpIso_inv_comp_π P W' (f.mapElements.op.obj a)

private theorem colimitWithWeightMap_id (W : C ⥤ Type w) :
    colimitWithWeightMap P (𝟙 W) = 𝟙 _ :=
  (chosenWeightedColimits P).map_id W

private theorem colimitWithWeightMap_comp {W W' W'' : C ⥤ Type w}
    (f : W ⟶ W') (g : W' ⟶ W'') :
    colimitWithWeightMap P (f ≫ g) = colimitWithWeightMap P f ≫ colimitWithWeightMap P g :=
  (chosenWeightedColimits P).map_comp f g

/-- The colimit against a covariant weight, functorial in the weight. -/
noncomputable abbrev colimitWithWeight : (C ⥤ Type w) ⥤ A where
  obj W := colimit ((π W).op ⋙ P)
  map f := colimitWithWeightMap P f
  map_id W := by exact colimitWithWeightMap_id P W
  map_comp f g := by exact colimitWithWeightMap_comp P f g

/-- A weight map sends each colimit injection to the injection indexed by its image. -/
@[reassoc (attr := simp)]
theorem ι_colimitWithWeight_map {W W' : C ⥤ Type w} (f : W ⟶ W') (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ (colimitWithWeight P).map f =
      colimit.ι ((π W').op ⋙ P) (f.mapElements.op.obj a) :=
  ι_colimitWithWeightMap P f a

end WeightedColimits

end CategoryTheory.Functor.Elements
