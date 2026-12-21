/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Preadditive.Transfer
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Preadditive structure and biproducts on categorical pullbacks

For additive functors `F : A ⥤ B` and `G : C ⥤ B` between preadditive categories, the categorical
pullback `F ⊡ G` inherits a preadditive structure with componentwise addition and zero morphisms,
and both projections `π₁ F G` and `π₂ F G` are additive. A functor into `F ⊡ G` is additive
whenever its compositions with both projections are additive. When `A` and `C` have zero
objects (respectively binary biproducts), so does `F ⊡ G`, computed componentwise using the
preserved zero objects (respectively biproducts) in `B`.
-/

public section

open scoped ZeroObject

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  (F : A ⥤ B) (G : C ⥤ B)

/-- Regard an invertible comparison as an arrow in the comma category. -/
def toComma : F ⊡ G ⥤ Comma F G where
  obj x := ⟨x.fst, x.snd, x.iso.hom⟩
  map f := ⟨f.fst, f.snd, f.w⟩

@[simp] theorem toComma_obj_left (x : F ⊡ G) : ((toComma F G).obj x).left = x.fst := (rfl)
@[simp] theorem toComma_obj_right (x : F ⊡ G) : ((toComma F G).obj x).right = x.snd := (rfl)
@[simp] theorem toComma_obj_hom (x : F ⊡ G) :
    ((toComma F G).obj x).hom = eqToHom (by rw [toComma_obj_left]) ≫ x.iso.hom ≫
      eqToHom (by rw [toComma_obj_right]) := by
  change x.iso.hom = 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

@[simp] theorem toComma_map_left {x y : F ⊡ G} (f : x ⟶ y) :
    ((toComma F G).map f).left = eqToHom (toComma_obj_left F G x) ≫ f.fst ≫
      eqToHom (toComma_obj_left F G y).symm := by
  change f.fst = 𝟙 _ ≫ f.fst ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

@[simp] theorem toComma_map_right {x y : F ⊡ G} (f : x ⟶ y) :
    ((toComma F G).map f).right = eqToHom (toComma_obj_right F G x) ≫ f.snd ≫
      eqToHom (toComma_obj_right F G y).symm := by
  change f.snd = 𝟙 _ ≫ f.snd ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The functor `toComma F G` is fully faithful. -/
def fullyFaithfulToComma : (toComma F G).FullyFaithful where
  preimage f := ⟨f.left, f.right, f.w⟩
  map_preimage _ := (rfl)
  preimage_map _ := (rfl)

/-- A faithful second functor makes the first projection faithful on morphisms. -/
theorem hom_ext_of_faithful {F : A ⥤ B} {G : C ⥤ B} [G.Faithful] {x y : F ⊡ G}
    {a b : x ⟶ y} (h : a.fst = b.fst) : a = b := by
  refine hom_ext h (G.map_injective ?_)
  apply (cancel_epi x.iso.hom).mp
  rw [← a.w, ← b.w, h]

/-- In a pullback along the identity, the source isomorphism determines the target component. -/
noncomputable def isoOfFst {F : A ⥤ B} {x y : F ⊡ (𝟭 B)} (e : x.fst ≅ y.fst) : x ≅ y :=
  mkIso e (x.iso.symm ≪≫ F.mapIso e ≪≫ y.iso) (by simp)

@[simp] theorem isoOfFst_hom_fst {F : A ⥤ B} {x y : F ⊡ (𝟭 B)} (e : x.fst ≅ y.fst) :
    (isoOfFst (x := x) (y := y) e).hom.fst = e.hom := (rfl)

@[simp] theorem isoOfFst_inv_fst {F : A ⥤ B} {x y : F ⊡ (𝟭 B)} (e : x.fst ≅ y.fst) :
    (isoOfFst (x := x) (y := y) e).inv.fst = e.inv := (rfl)

@[simp] theorem isoOfFst_hom_snd {F : A ⥤ B} {x y : F ⊡ (𝟭 B)} (e : x.fst ≅ y.fst) :
    (isoOfFst (x := x) (y := y) e).hom.snd = x.iso.inv ≫ F.map e.hom ≫ y.iso.hom := (rfl)

@[simp] theorem isoOfFst_inv_snd {F : A ⥤ B} {x y : F ⊡ (𝟭 B)} (e : x.fst ≅ y.fst) :
    (isoOfFst (x := x) (y := y) e).inv.snd = (y.iso.inv ≫ F.map e.inv) ≫ x.iso.hom := (rfl)

section Zero

variable [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

instance instHasZeroMorphisms : HasZeroMorphisms (F ⊡ G) where
  zero _ _ := ⟨⟨0, 0, by simp⟩⟩
  comp_zero _ _ := hom_ext Limits.comp_zero Limits.comp_zero
  zero_comp _ _ _ _ := hom_ext Limits.zero_comp Limits.zero_comp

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

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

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

end BinaryBiproducts

end CategoryTheory.Limits.CategoricalPullback
