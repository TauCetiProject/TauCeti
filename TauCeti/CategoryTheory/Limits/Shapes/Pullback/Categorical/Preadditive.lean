/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Preadditive structure and biproducts on categorical pullbacks

For additive functors `F : A ⥤ B` and `G : C ⥤ B` between preadditive categories, the categorical
pullback `F ⊡ G` inherits a preadditive structure with componentwise addition and zero morphisms,
and both projections `π₁ F G` and `π₂ F G` are additive. A functor into `F ⊡ G` is additive
whenever its compositions with both projections are additive. When `A`, `B`, and `C` have a zero
object (respectively binary biproducts), so does `F ⊡ G`, computed componentwise.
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
  homGroup x y :=
    { zero := ⟨0, 0, by simp⟩
      add f g := ⟨f.fst + g.fst, f.snd + g.snd, by
        simp [Preadditive.add_comp, Preadditive.comp_add, f.w, g.w]⟩
      neg f := ⟨-f.fst, -f.snd, by simp [f.w]⟩
      sub f g := ⟨f.fst - g.fst, f.snd - g.snd, by
        simp [Preadditive.sub_comp, Preadditive.comp_sub, f.w, g.w]⟩
      nsmul n f := ⟨n • f.fst, n • f.snd, by
        simp only [Functor.map_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul, f.w]⟩
      zsmul n f := ⟨n • f.fst, n • f.snd, by
        simp only [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, f.w]⟩
      add_assoc _ _ _ := hom_ext (add_assoc _ _ _) (add_assoc _ _ _)
      zero_add _ := hom_ext (zero_add _) (zero_add _)
      add_zero _ := hom_ext (add_zero _) (add_zero _)
      nsmul_zero _ := hom_ext (zero_smul _ _) (zero_smul _ _)
      nsmul_succ _ _ := hom_ext (succ_nsmul _ _) (succ_nsmul _ _)
      zsmul_zero' _ := hom_ext (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' _ _ := hom_ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' _ _ := hom_ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
      sub_eq_add_neg _ _ := hom_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
      neg_add_cancel _ := hom_ext (neg_add_cancel _) (neg_add_cancel _)
      add_comm _ _ := hom_ext (add_comm _ _) (add_comm _ _) }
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
theorem functor_additive_of_comp_π {X : Type u₄} [Category.{v₄} X] [Preadditive X]
    (K : X ⥤ F ⊡ G) [(K ⋙ π₁ F G).Additive] [(K ⋙ π₂ F G).Additive] : K.Additive where
  map_add := fun {_ _} f g ↦ hom_ext
    ((K ⋙ π₁ F G).map_add (f := f) (g := g))
    ((K ⋙ π₂ F G).map_add (f := f) (g := g))

section ZeroObject

variable [HasZeroObject A] [HasZeroObject B] [HasZeroObject C]

/-- The categorical pullback of additive functors between preadditive categories with zero objects
has a zero object, formed from the component zero objects. -/
instance instHasZeroObject : HasZeroObject (F ⊡ G) := by
  refine ⟨⟨⟨0, 0, F.mapZeroObject ≪≫ G.mapZeroObject.symm⟩, ?_, ?_⟩⟩
  · intro x
    refine ⟨⟨0⟩, fun f ↦ hom_ext ?_ ?_⟩
    · exact (isZero_zero A).eq_of_src f.fst 0
    · exact (isZero_zero C).eq_of_src f.snd 0
  · intro x
    refine ⟨⟨0⟩, fun f ↦ hom_ext ?_ ?_⟩
    · exact (isZero_zero A).eq_of_tgt f.fst 0
    · exact (isZero_zero C).eq_of_tgt f.snd 0

end ZeroObject

section BinaryBiproducts

variable [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts C]

/-- The componentwise binary bicone in `F ⊡ G`. -/
noncomputable def binaryBicone (x y : F ⊡ G) : BinaryBicone x y :=
  let isoF : F.obj (x.fst ⊞ y.fst) ≅ F.obj x.fst ⊞ F.obj y.fst :=
    { hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
      inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp] }
  let isoG : G.obj x.snd ⊞ G.obj y.snd ≅ G.obj (x.snd ⊞ y.snd) :=
    { hom := biprod.desc (G.map biprod.inl) (G.map biprod.inr)
      inv := biprod.lift (G.map biprod.fst) (G.map biprod.snd)
      hom_inv_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← G.map_comp]
      inv_hom_id := by
        rw [biprod.lift_desc, ← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id] }
  { pt := ⟨x.fst ⊞ y.fst, x.snd ⊞ y.snd, isoF ≪≫ biprod.mapIso x.iso y.iso ≪≫ isoG⟩
    fst := ⟨biprod.fst, biprod.fst, by
      have h : biprod.desc (G.map (biprod.inl (X := x.snd) (Y := y.snd)))
            (G.map (biprod.inr (X := x.snd) (Y := y.snd))) ≫
          G.map (biprod.fst (X := x.snd) (Y := y.snd)) = biprod.fst := by
        apply biprod.hom_ext' <;> simp [← G.map_comp]
      simp [isoF, isoG, Category.assoc, h]⟩
    snd := ⟨biprod.snd, biprod.snd, by
      have h : biprod.desc (G.map (biprod.inl (X := x.snd) (Y := y.snd)))
            (G.map (biprod.inr (X := x.snd) (Y := y.snd))) ≫
          G.map (biprod.snd (X := x.snd) (Y := y.snd)) = biprod.snd := by
        apply biprod.hom_ext' <;> simp [← G.map_comp]
      simp [isoF, isoG, Category.assoc, h]⟩
    inl := ⟨biprod.inl, biprod.inl, by
      have h : F.map (biprod.inl (X := x.fst) (Y := y.fst)) ≫
          biprod.lift (F.map (biprod.fst (X := x.fst) (Y := y.fst)))
            (F.map (biprod.snd (X := x.fst) (Y := y.fst))) = biprod.inl := by
        apply biprod.hom_ext <;> simp [← F.map_comp]
      simp [isoF, isoG, ← Category.assoc, h]
      simp [Category.assoc]⟩
    inr := ⟨biprod.inr, biprod.inr, by
      have h : F.map (biprod.inr (X := x.fst) (Y := y.fst)) ≫
          biprod.lift (F.map (biprod.fst (X := x.fst) (Y := y.fst)))
            (F.map (biprod.snd (X := x.fst) (Y := y.fst))) = biprod.inr := by
        apply biprod.hom_ext <;> simp [← F.map_comp]
      simp [isoF, isoG, ← Category.assoc, h]
      simp [Category.assoc]⟩
    inl_fst := hom_ext biprod.inl_fst biprod.inl_fst
    inl_snd := hom_ext biprod.inl_snd biprod.inl_snd
    inr_fst := hom_ext biprod.inr_fst biprod.inr_fst
    inr_snd := hom_ext biprod.inr_snd biprod.inr_snd }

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
