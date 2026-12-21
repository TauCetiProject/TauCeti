/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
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
  [Preadditive A] [Preadditive B] [Preadditive C]
  (F : A ⥤ B) (G : C ⥤ B) [F.Additive] [G.Additive]

/-- The categorical pullback of two additive functors between preadditive categories is
preadditive, with componentwise morphism addition. -/
instance instPreadditive : Preadditive (F ⊡ G) where
  homGroup x y := by
    letI : Zero (x ⟶ y) := ⟨⟨0, 0, by simp⟩⟩
    letI : Add (x ⟶ y) := ⟨fun f g ↦ ⟨f.fst + g.fst, f.snd + g.snd, by
      simp [Preadditive.add_comp, Preadditive.comp_add, f.w, g.w]⟩⟩
    letI : Neg (x ⟶ y) := ⟨fun f ↦ ⟨-f.fst, -f.snd, by simp [f.w]⟩⟩
    letI : Sub (x ⟶ y) := ⟨fun f g ↦ ⟨f.fst - g.fst, f.snd - g.snd, by
      simp [Preadditive.sub_comp, Preadditive.comp_sub, f.w, g.w]⟩⟩
    letI : SMul ℕ (x ⟶ y) := ⟨fun n f ↦ ⟨n • f.fst, n • f.snd, by
      simp only [Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, f.w]⟩⟩
    letI : SMul ℤ (x ⟶ y) := ⟨fun n f ↦ ⟨n • f.fst, n • f.snd, by
      simp only [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, f.w]⟩⟩
    exact Function.Injective.addCommGroup (fun f : x ⟶ y ↦ (f.fst, f.snd))
      (fun _ _ h ↦ hom_ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

variable {F G}

@[simp] lemma zero_fst (x y : F ⊡ G) : (0 : x ⟶ y).fst = 0 := rfl
@[simp] lemma zero_snd (x y : F ⊡ G) : (0 : x ⟶ y).snd = 0 := rfl
@[simp] lemma add_fst {x y : F ⊡ G} (f g : x ⟶ y) : (f + g).fst = f.fst + g.fst := rfl
@[simp] lemma add_snd {x y : F ⊡ G} (f g : x ⟶ y) : (f + g).snd = f.snd + g.snd := rfl
@[simp] lemma neg_fst {x y : F ⊡ G} (f : x ⟶ y) : (-f).fst = -f.fst := rfl
@[simp] lemma neg_snd {x y : F ⊡ G} (f : x ⟶ y) : (-f).snd = -f.snd := rfl
@[simp] lemma sub_fst {x y : F ⊡ G} (f g : x ⟶ y) : (f - g).fst = f.fst - g.fst := rfl
@[simp] lemma sub_snd {x y : F ⊡ G} (f g : x ⟶ y) : (f - g).snd = f.snd - g.snd := rfl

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

section ZeroObject

variable [HasZeroObject A] [HasZeroObject C]

/-- The categorical pullback of additive functors between preadditive categories with zero objects
has a zero object, formed from the component zero objects. -/
instance instHasZeroObject : HasZeroObject (F ⊡ G) := by
  let z : F ⊡ G :=
    ⟨0, 0, (F.map_isZero (isZero_zero A)).iso (G.map_isZero (isZero_zero C))⟩
  exact ((IsZero.iff_id_eq_zero z).mpr (hom_ext id_zero id_zero)).hasZeroObject

end ZeroObject

section BinaryBiproducts

variable [HasBinaryBiproducts A] [HasBinaryBiproducts C]

/-- The componentwise binary bicone in `F ⊡ G`. -/
@[expose] noncomputable def binaryBicone (x y : F ⊡ G) : BinaryBicone x y :=
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  letI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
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

@[simp] theorem binaryBicone_pt_fst (x y : F ⊡ G) :
    (binaryBicone x y).pt.fst = (x.fst ⊞ y.fst) := (rfl)

@[simp] theorem binaryBicone_pt_snd (x y : F ⊡ G) :
    (binaryBicone x y).pt.snd = (x.snd ⊞ y.snd) := (rfl)

@[simp] theorem binaryBicone_pt_iso (x y : F ⊡ G) :
    letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
    letI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
    (binaryBicone x y).pt.iso =
      F.mapBiprod x.fst y.fst ≪≫ biprod.mapIso x.iso y.iso ≪≫ (G.mapBiprod x.snd y.snd).symm :=
  (rfl)

@[simp] theorem binaryBicone_fst_fst (x y : F ⊡ G) :
    (binaryBicone x y).fst.fst = biprod.fst := (rfl)

@[simp] theorem binaryBicone_fst_snd (x y : F ⊡ G) :
    (binaryBicone x y).fst.snd = biprod.fst := (rfl)

@[simp] theorem binaryBicone_snd_fst (x y : F ⊡ G) :
    (binaryBicone x y).snd.fst = biprod.snd := (rfl)

@[simp] theorem binaryBicone_snd_snd (x y : F ⊡ G) :
    (binaryBicone x y).snd.snd = biprod.snd := (rfl)

@[simp] theorem binaryBicone_inl_fst (x y : F ⊡ G) :
    (binaryBicone x y).inl.fst = biprod.inl := (rfl)

@[simp] theorem binaryBicone_inl_snd (x y : F ⊡ G) :
    (binaryBicone x y).inl.snd = biprod.inl := (rfl)

@[simp] theorem binaryBicone_inr_fst (x y : F ⊡ G) :
    (binaryBicone x y).inr.fst = biprod.inr := (rfl)

@[simp] theorem binaryBicone_inr_snd (x y : F ⊡ G) :
    (binaryBicone x y).inr.snd = biprod.inr := (rfl)

/-- The componentwise binary bicone in `F ⊡ G` is a bilimit. -/
noncomputable def binaryBiconeIsBilimit (x y : F ⊡ G) : (binaryBicone x y).IsBilimit :=
  isBinaryBilimitOfTotal (binaryBicone x y) <| hom_ext
    (biprod.total (X := x.fst) (Y := y.fst))
    (biprod.total (X := x.snd) (Y := y.snd))

/-- The categorical pullback of additive functors between preadditive categories with binary
biproducts has binary biproducts. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (F ⊡ G) where
  has_binary_biproduct x y :=
    HasBinaryBiproduct.mk ⟨binaryBicone x y, binaryBiconeIsBilimit x y⟩

end BinaryBiproducts

end CategoryTheory.Limits.CategoricalPullback
