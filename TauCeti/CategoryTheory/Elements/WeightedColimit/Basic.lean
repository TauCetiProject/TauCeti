/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.Limits.Types.Colimits
import all Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import all Mathlib.CategoryTheory.NatIso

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

/-- The weighted limit of an opposite diagram exists whenever the corresponding colimit does. -/
instance hasWeightedLimitRightOp (W : C ⥤ Type w) :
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

/-- The colimit against a covariant weight, functorial in the weight.

This is the transport of the dual weighted limit functor. The object field
names the chosen colimit so that the colimit's injections can be used directly
across imports, where `Functor.copyObj` is opaque. -/
noncomputable abbrev colimitWithWeight : (C ⥤ Type w) ⥤ A where
  obj W := colimit ((π W).op ⋙ P)
  map {W W'} f :=
    (((limitRightOpIsoOpColimit ((π W').op ⋙ P)).inv ≫
      Functor.weightedLimFlipObjMap f P.rightOp) ≫
        (limitRightOpIsoOpColimit ((π W).op ⋙ P)).hom).unop
  map_id W := by exact (chosenWeightedColimits P).map_id W
  map_comp f g := by exact (chosenWeightedColimits P).map_comp f g

/-- A weight map sends each colimit injection to the injection indexed by its image. -/
@[reassoc (attr := simp)]
theorem ι_colimitWithWeight_map {W W' : C ⥤ Type w} (f : W ⟶ W') (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ (colimitWithWeight P).map f =
      colimit.ι ((π W').op ⋙ P) (f.mapElements.op.obj a) := by
  apply Quiver.Hom.op_inj
  rw [op_comp]
  -- The bundled map is the opposite of the comparison-conjugated weighted limit map.
  simp only [colimitWithWeight, Quiver.Hom.op_unop]
  -- The displayed comparison maps are the two components of the chosen limit/colimit iso.
  change (((weightedLimRightOpIso P W').inv ≫ Functor.weightedLimFlipObjMap f P.rightOp) ≫
    (weightedLimRightOpIso P W).hom) ≫ (colimit.ι ((π W).op ⋙ P) a).op = _
  simp only [Category.assoc]
  rw [weightedLimRightOpIso_hom_comp_ι, Functor.weightedLimObjObjMap_π f P.rightOp a.unop.val]
  exact weightedLimRightOpIso_inv_comp_π P W' (f.mapElements.op.obj a)

end WeightedColimits

section Desc

variable {C : Type*} [Category* C] {A : Type*} [Category* A]

variable {W : C ⥤ Type w} {P : Cᵒᵖ ⥤ A} [HasColimit ((π W).op ⋙ P)]

variable (W P) in
/-- The inclusions into a weighted colimit are compatible with the maps of the weight and the
restriction maps of the presheaf. -/
@[reassoc (attr := simp)]
theorem map_comp_ι_weightedColimit {c d : C} (g : c ⟶ d) (x : W.obj c) :
    P.map g.op ≫ colimit.ι ((π W).op ⋙ P) (op (W.elementsMk c x)) =
      colimit.ι ((π W).op ⋙ P) (op (W.elementsMk d (W.map g x))) :=
  colimit.w ((π W).op ⋙ P) (Quiver.Hom.op (homMk g rfl : W.elementsMk c x ⟶ W.elementsMk d _))

/-- A family of maps `P.obj (op c) ⟶ M` indexed by the elements of the weight and compatible with
its maps induces a map out of the weighted colimit. -/
noncomputable def weightedColimitDesc {M : A} (f : ∀ c, W.obj c → (P.obj (op c) ⟶ M))
    (hf : ∀ ⦃c d : C⦄ (g : c ⟶ d) (x : W.obj c), P.map g.op ≫ f c x = f d (W.map g x)) :
    colimit ((π W).op ⋙ P) ⟶ M :=
  colimit.desc ((π W).op ⋙ P)
    { pt := M
      ι.app a := f a.unop.obj a.unop.val
      ι.naturality _ _ g := (hf g.unop.hom _).trans
        ((congrArg (f _) g.unop.map_val).trans (Category.comp_id _).symm) }

/-- The map induced by a compatible family restricts to the family along the inclusions. -/
@[reassoc (attr := simp)]
theorem ι_weightedColimitDesc {M : A} (f : ∀ c, W.obj c → (P.obj (op c) ⟶ M))
    (hf : ∀ ⦃c d : C⦄ (g : c ⟶ d) (x : W.obj c), P.map g.op ≫ f c x = f d (W.map g x))
    (a : W.Elementsᵒᵖ) :
    colimit.ι ((π W).op ⋙ P) a ≫ weightedColimitDesc f hf = f a.unop.obj a.unop.val :=
  colimit.ι_desc _ _

end Desc

section Preservation

variable {C : Type*} [Category* C] {A : Type*} [Category* A]
variable (P : Cᵒᵖ ⥤ A)
variable [∀ W : C ⥤ Type w, HasColimit ((π W).op ⋙ P)]
variable {J : Type*} [Category* J] {W : J ⥤ C ⥤ Type w} (t : Cocone W)

private noncomputable def weightedCoconeTypes (s : Cocone (W ⋙ colimitWithWeight P)) (X : C) :
    (W ⋙ (evaluation C (Type w)).obj X).CoconeTypes where
  pt := P.obj (op X) ⟶ s.pt
  ι j x := colimit.ι ((π (W.obj j)).op ⋙ P) (op ((W.obj j).elementsMk X x)) ≫ s.ι.app j
  ι_naturality {j k} f := by
    funext x
    have h := congrArg
      (colimit.ι ((π (W.obj j)).op ⋙ P) (op ((W.obj j).elementsMk X x)) ≫ ·) (s.w f)
    simpa only [Functor.comp_map, Category.assoc, ι_colimitWithWeight_map_assoc,
      Functor.const_obj_map, Category.comp_id] using! h

variable (ht : ∀ X : C, IsColimit (((evaluation C (Type w)).obj X).mapCocone t))

private noncomputable def weightedDescLeg (s : Cocone (W ⋙ colimitWithWeight P))
    (X : C) (x : t.pt.obj X) : P.obj (op X) ⟶ s.pt :=
  ((Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨ht X⟩).desc
    (weightedCoconeTypes P s X) x

private theorem weightedDescLeg_apply (s : Cocone (W ⋙ colimitWithWeight P))
    (j : J) (X : C) (x : (W.obj j).obj X) :
    weightedDescLeg P t ht s X ((t.ι.app j).app X x) =
      colimit.ι ((π (W.obj j)).op ⋙ P) (op ((W.obj j).elementsMk X x)) ≫ s.ι.app j :=
  Functor.CoconeTypes.IsColimit.fac_apply
    ((Types.isColimit_iff_coconeTypesIsColimit _).mp ⟨ht X⟩) _ j x

private theorem weightedDescLeg_natural (s : Cocone (W ⋙ colimitWithWeight P))
    {X Y : C} (f : X ⟶ Y) (x : t.pt.obj X) :
    P.map f.op ≫ weightedDescLeg P t ht s X x =
      weightedDescLeg P t ht s Y (t.pt.map f x) := by
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (ht X) x
  have hn := (t.ι.app j).naturality_apply f y
  -- On a stage weight, the functor-category evaluation reads its object and map
  -- directly as `(W.obj j).obj` and `(W.obj j).map`.
  change (t.ι.app j).app Y ((W.obj j).map f y) =
    t.pt.map f ((t.ι.app j).app X y) at hn
  -- Evaluating the cocone leg at X gives the component of the weight map.
  change P.map f.op ≫ weightedDescLeg P t ht s X ((t.ι.app j).app X y) =
    weightedDescLeg P t ht s Y (t.pt.map f ((t.ι.app j).app X y))
  rw [← hn, weightedDescLeg_apply, weightedDescLeg_apply]
  let a := (W.obj j).elementsMk X y
  let b := (W.obj j).elementsMk Y ((W.obj j).map f y)
  let g : a ⟶ b := homMk f rfl
  exact (reassoc_of% colimit.w ((π (W.obj j)).op ⋙ P) g.op) (s.ι.app j)

private noncomputable def weightedDescCocone (s : Cocone (W ⋙ colimitWithWeight P)) :
    Cocone ((π t.pt).op ⋙ P) where
  pt := s.pt
  ι.app x := weightedDescLeg P t ht s x.unop.obj x.unop.val
  ι.naturality x y f := by
    simp only [Functor.const_obj_map]
    exact (weightedDescLeg_natural P t ht s f.unop.hom y.unop.val).trans
      ((congrArg (weightedDescLeg P t ht s x.unop.obj) f.unop.map_val).trans
        (Category.comp_id _).symm)

/-- Weighting a presheaf by a pointwise colimit of weights gives the colimit of
the corresponding weighted colimits.

The proof follows the dual of Mathlib's `Functor.weightedLimFlipObj'.preservesLimit'`
in `Mathlib.CategoryTheory.Limits.Weighted.PreservesLimit`. Here the weighted
colimits are described by injections, and the cocone is assumed colimiting
at each object of the source category. This gives the universal property
without assuming all colimits of the indexing shape exist in the weight universe. -/
noncomputable def isColimitMapCoconeColimitWithWeight :
    IsColimit ((colimitWithWeight P).mapCocone t) where
  desc s := colimit.desc ((π t.pt).op ⋙ P) (weightedDescCocone P t ht s)
  fac s j := by
    apply colimit.hom_ext
    intro x
    -- The mapped cocone leg is the action of the weight transformation.
    change colimit.ι _ x ≫ (colimitWithWeight P).map (t.ι.app j) ≫ _ = _
    exact (ι_colimitWithWeight_map_assoc P (t.ι.app j) x _).trans
      ((colimit.ι_desc (weightedDescCocone P t ht s) _).trans
        (weightedDescLeg_apply P t ht s j x.unop.obj x.unop.val))
  uniq s m hm := by
    apply colimit.hom_ext (F := (π t.pt).op ⋙ P)
    intro x
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit (ht x.unop.obj) x.unop.val
    let a := op ((W.obj j).elementsMk x.unop.obj y)
    have hx : (t.ι.app j).mapElements.op.obj a = x := by
      exact congrArg (fun z : t.pt.obj x.unop.obj ↦ op (t.pt.elementsMk x.unop.obj z)) hy
    have hleg : (colimitWithWeight P).map (t.ι.app j) ≫ m = s.ι.app j := hm j
    simp only [colimitWithWeight] at hleg
    rw [← hx]
    exact ((ι_colimitWithWeight_map_assoc P (t.ι.app j) a m).symm.trans
      ((congrArg (colimit.ι ((π (W.obj j)).op ⋙ P) a ≫ ·) hleg).trans
        (weightedDescLeg_apply P t ht s j x.unop.obj y).symm)).trans
      (colimit.ι_desc (weightedDescCocone P t ht s) ((t.ι.app j).mapElements.op.obj a)).symm

end Preservation

end CategoryTheory.Functor.Elements
