/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Preadditive structure and biproducts on categorical pullbacks

For additive functors `F : A ⥤ B` and `G : C ⥤ B` between preadditive categories, the categorical
pullback `F ⊡ G` inherits a preadditive structure with componentwise addition and zero morphisms,
and both projections `π₁ F G` and `π₂ F G` are additive. A functor into `F ⊡ G` is additive
whenever its compositions with both projections are additive. When `A` and `C` have zero
objects (respectively binary biproducts), so does `F ⊡ G`, computed componentwise using the
preserved zero objects (respectively biproducts) in `B`. The fully faithful functor
`toComma F G` transports the preadditive structure from the comma category.
-/

public section

open scoped ZeroObject

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  (F : A ⥤ B) (G : C ⥤ B)

section Zero

variable [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

instance instHasZeroMorphisms : HasZeroMorphisms (F ⊡ G) where
  zero _ _ := ⟨⟨0, 0, by simp⟩⟩
  comp_zero _ _ := hom_ext Limits.comp_zero Limits.comp_zero
  zero_comp _ _ _ _ := hom_ext Limits.zero_comp Limits.zero_comp

instance instPreservesZeroMorphismsπ₁ : (π₁ F G).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance instPreservesZeroMorphismsπ₂ : (π₂ F G).PreservesZeroMorphisms where
  map_zero _ _ := rfl

variable {F G}

@[simp] lemma zero_fst (x y : F ⊡ G) : (0 : x ⟶ y).fst = 0 := (rfl)
@[simp] lemma zero_snd (x y : F ⊡ G) : (0 : x ⟶ y).snd = 0 := (rfl)

section BinaryBicone

variable (x y : F ⊡ G) [HasBinaryBiproduct x.fst y.fst] [HasBinaryBiproduct x.snd y.snd]
  [PreservesBinaryBiproduct x.fst y.fst F] [PreservesBinaryBiproduct x.snd y.snd G]

/-- The componentwise binary bicone in `F ⊡ G`. -/
-- Its point must reduce in the types of the comparison and four biproduct arrow formulas.
@[expose] noncomputable def binaryBicone : BinaryBicone x y :=
  let isoF := F.mapBiprod x.fst y.fst
  let isoG := (G.mapBiprod x.snd y.snd).symm
  { pt := ⟨x.fst ⊞ y.fst, x.snd ⊞ y.snd, isoF ≪≫ biprod.mapIso x.iso y.iso ≪≫ isoG⟩
    fst := ⟨biprod.fst, biprod.fst, by simp [isoF, isoG]⟩
    snd := ⟨biprod.snd, biprod.snd, by simp [isoF, isoG]⟩
    inl := ⟨biprod.inl, biprod.inl, by simp [isoF, isoG]⟩
    inr := ⟨biprod.inr, biprod.inr, by simp [isoF, isoG]⟩
    inl_fst := hom_ext biprod.inl_fst biprod.inl_fst
    inl_snd := hom_ext biprod.inl_snd biprod.inl_snd
    inr_fst := hom_ext biprod.inr_fst biprod.inr_fst
    inr_snd := hom_ext biprod.inr_snd biprod.inr_snd }

@[simp] theorem binaryBicone_pt_fst :
    (binaryBicone x y).pt.fst = (x.fst ⊞ y.fst) := (rfl)

@[simp] theorem binaryBicone_pt_snd :
    (binaryBicone x y).pt.snd = (x.snd ⊞ y.snd) := (rfl)

@[simp] theorem binaryBicone_pt_iso :
    (binaryBicone x y).pt.iso =
      F.mapBiprod x.fst y.fst ≪≫ biprod.mapIso x.iso y.iso ≪≫ (G.mapBiprod x.snd y.snd).symm :=
  (rfl)

@[simp] theorem binaryBicone_fst_fst :
    (binaryBicone x y).fst.fst = biprod.fst := (rfl)

@[simp] theorem binaryBicone_fst_snd :
    (binaryBicone x y).fst.snd = biprod.fst := (rfl)

@[simp] theorem binaryBicone_snd_fst :
    (binaryBicone x y).snd.fst = biprod.snd := (rfl)

@[simp] theorem binaryBicone_snd_snd :
    (binaryBicone x y).snd.snd = biprod.snd := (rfl)

@[simp] theorem binaryBicone_inl_fst :
    (binaryBicone x y).inl.fst = biprod.inl := (rfl)

@[simp] theorem binaryBicone_inl_snd :
    (binaryBicone x y).inl.snd = biprod.inl := (rfl)

@[simp] theorem binaryBicone_inr_fst :
    (binaryBicone x y).inr.fst = biprod.inr := (rfl)

@[simp] theorem binaryBicone_inr_snd :
    (binaryBicone x y).inr.snd = biprod.inr := (rfl)

end BinaryBicone

variable [HasZeroObject A] [HasZeroObject C]

/-- The categorical pullback of zero-preserving functors between categories with zero objects
has a zero object, formed from the component zero objects. -/
instance instHasZeroObject : HasZeroObject (F ⊡ G) := by
  let z : F ⊡ G :=
    ⟨0, 0, (F.map_isZero (isZero_zero A)).iso (G.map_isZero (isZero_zero C))⟩
  exact ((IsZero.iff_id_eq_zero z).mpr (hom_ext id_zero id_zero)).hasZeroObject

end Zero

variable [Preadditive A] [Preadditive B] [Preadditive C] [F.Additive] [G.Additive]

/-- Pull back the preadditive structure of the comma category. -/
instance instPreadditive : Preadditive (F ⊡ G) :=
  Preadditive.ofFullyFaithful (fullyFaithfulToComma F G)

variable {F G}

@[simp] lemma add_fst {x y : F ⊡ G} (f g : x ⟶ y) : (f + g).fst = f.fst + g.fst := (rfl)
@[simp] lemma add_snd {x y : F ⊡ G} (f g : x ⟶ y) : (f + g).snd = f.snd + g.snd := (rfl)
@[simp] lemma neg_fst {x y : F ⊡ G} (f : x ⟶ y) : (-f).fst = -f.fst := (rfl)
@[simp] lemma neg_snd {x y : F ⊡ G} (f : x ⟶ y) : (-f).snd = -f.snd := (rfl)
@[simp] lemma sub_fst {x y : F ⊡ G} (f g : x ⟶ y) : (f - g).fst = f.fst - g.fst := (rfl)
@[simp] lemma sub_snd {x y : F ⊡ G} (f g : x ⟶ y) : (f - g).snd = f.snd - g.snd := (rfl)

variable (F G)

/-- The first projection from the categorical pullback of additive functors is additive. -/
instance instAdditiveπ₁ : (π₁ F G).Additive where

/-- The second projection from the categorical pullback of additive functors is additive. -/
instance instAdditiveπ₂ : (π₂ F G).Additive where

variable {F G}

/-- A functor into `F ⊡ G` is additive when its compositions with both projections are. -/
theorem _root_.CategoryTheory.Functor.additive_of_comp_categoricalPullback_π
    {X : Type u₄} [Category.{v₄} X] [Preadditive X] (K : X ⥤ F ⊡ G)
    [(K ⋙ π₁ F G).Additive] [(K ⋙ π₂ F G).Additive] : K.Additive where
  map_add := fun {_ _} f g ↦ hom_ext
    ((K ⋙ π₁ F G).map_add (f := f) (g := g))
    ((K ⋙ π₂ F G).map_add (f := f) (g := g))

section BinaryBiproducts

/-- The componentwise binary bicone in `F ⊡ G` is a bilimit. -/
noncomputable def binaryBiconeIsBilimit (x y : F ⊡ G)
    [HasBinaryBiproduct x.fst y.fst] [HasBinaryBiproduct x.snd y.snd] :
    (binaryBicone x y).IsBilimit :=
  isBinaryBilimitOfTotal (binaryBicone x y) <| hom_ext
    (biprod.total (X := x.fst) (Y := y.fst))
    (biprod.total (X := x.snd) (Y := y.snd))

/-- The categorical pullback of additive functors between preadditive categories with binary
biproducts has binary biproducts. -/
instance instHasBinaryBiproducts [HasBinaryBiproducts A] [HasBinaryBiproducts C] :
    HasBinaryBiproducts (F ⊡ G) where
  has_binary_biproduct x y :=
    HasBinaryBiproduct.mk ⟨binaryBicone x y, binaryBiconeIsBilimit x y⟩

private theorem mapBiprod_comp_iso {X : Type u₄} [Category.{v₄} X] [HasZeroMorphisms X]
    (H : X ⥤ A) [H.PreservesZeroMorphisms] [PreservesBinaryBiproducts H]
    (x y : X) [HasBinaryBiproduct x y] [HasBinaryBiproduct (H.obj x) (H.obj y)] :
    F.mapIso (H.mapBiprod x y) ≪≫ F.mapBiprod (H.obj x) (H.obj y) =
      (H ⋙ F).mapBiprod x y := by
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, H.mapBiprod_hom, biprod.map_lift_mapBiprod,
    Functor.mapBiprod_hom]
  -- Both lifts use the maps of the projections under the composite functor.
  rfl

/-- The comparison of the canonical binary biproduct is the biproduct of the two comparisons,
transported along the projection and functor biproduct isomorphisms. -/
theorem biprod_iso [HasBinaryBiproducts A] [HasBinaryBiproducts C] (x y : F ⊡ G) :
    (x ⊞ y).iso =
      (F.mapIso ((π₁ F G).mapBiprod x y) ≪≫ F.mapBiprod x.fst y.fst) ≪≫
        biprod.mapIso x.iso y.iso ≪≫
        (G.mapIso ((π₂ F G).mapBiprod x y) ≪≫ G.mapBiprod x.snd y.snd).symm := by
  let eF : F.obj (x ⊞ y).fst ≅ F.obj x.fst ⊞ F.obj y.fst := (π₁ F G ⋙ F).mapBiprod x y
  let eG : G.obj (x ⊞ y).snd ≅ G.obj x.snd ⊞ G.obj y.snd := (π₂ F G ⋙ G).mapBiprod x y
  refine Eq.trans (b := eF ≪≫ biprod.mapIso x.iso y.iso ≪≫ eG.symm) ?_ ?_
  swap
  · exact congrArg₂ (fun a b ↦ a ≪≫ biprod.mapIso x.iso y.iso ≪≫ b.symm)
      (mapBiprod_comp_iso (F := F) (π₁ F G) x y).symm
      (mapBiprod_comp_iso (F := G) (π₂ F G) x y).symm
  apply Iso.ext
  apply (cancel_mono eG.hom).mp
  -- Express the composite isomorphism as the three underlying comparison maps.
  change _ ≫ eG.hom = (eF.hom ≫ (biprod.mapIso x.iso y.iso).hom ≫ eG.inv) ≫ eG.hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hF₁ : eF.hom ≫ biprod.fst = F.map (biprod.fst : x ⊞ y ⟶ x).fst :=
    biprod.lift_fst (F.map (biprod.fst : x ⊞ y ⟶ x).fst) (F.map (biprod.snd : x ⊞ y ⟶ y).fst)
  have hF₂ : eF.hom ≫ biprod.snd = F.map (biprod.snd : x ⊞ y ⟶ y).fst :=
    biprod.lift_snd (F.map (biprod.fst : x ⊞ y ⟶ x).fst) (F.map (biprod.snd : x ⊞ y ⟶ y).fst)
  have hG₁ : eG.hom ≫ biprod.fst = G.map (biprod.fst : x ⊞ y ⟶ x).snd :=
    biprod.lift_fst (G.map (biprod.fst : x ⊞ y ⟶ x).snd) (G.map (biprod.snd : x ⊞ y ⟶ y).snd)
  have hG₂ : eG.hom ≫ biprod.snd = G.map (biprod.snd : x ⊞ y ⟶ y).snd :=
    biprod.lift_snd (G.map (biprod.fst : x ⊞ y ⟶ x).snd) (G.map (biprod.snd : x ⊞ y ⟶ y).snd)
  apply biprod.hom_ext
  · rw [Category.assoc, hG₁, Category.assoc, biprod.mapIso_hom, biprod.map_fst,
      ← Category.assoc, hF₁]
    exact (biprod.fst : x ⊞ y ⟶ x).w.symm
  · rw [Category.assoc, hG₂, Category.assoc, biprod.mapIso_hom, biprod.map_snd,
      ← Category.assoc, hF₂]
    exact (biprod.snd : x ⊞ y ⟶ y).w.symm

end BinaryBiproducts

end CategoryTheory.Limits.CategoricalPullback
