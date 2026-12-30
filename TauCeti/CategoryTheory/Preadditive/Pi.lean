/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Indexed products of preadditive categories

An indexed product `∀ i, C i` of preadditive categories is preadditive, with componentwise addition
of morphisms. Evaluation and reindexing are additive, and a functor into the product is
additive when its components are. More generally, in a product of categories with zero
morphisms, binary biproducts are computed componentwise whenever they exist in the factors.
-/

public section

universe w v u v' u'

namespace CategoryTheory.Pi

open Limits

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- An indexed product of preadditive categories is preadditive, with componentwise addition. -/
instance preadditive [∀ i, Preadditive (C i)] : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := funext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

section Preadditive

variable [∀ i, Preadditive (C i)] {X Y : ∀ i, C i}

@[simp]
theorem hom_add_apply (f g : X ⟶ Y) (i : I) : (f + g) i = f i + g i := (rfl)

@[simp]
theorem hom_neg_apply (f : X ⟶ Y) (i : I) : (-f) i = -f i := (rfl)

@[simp]
theorem hom_sub_apply (f g : X ⟶ Y) (i : I) : (f - g) i = f i - g i := (rfl)

instance additive_eval (i : I) : (Pi.eval C i).Additive where

/-- Reindexing a family is additive for any map of index types. -/
instance additive_comap {J : Type*} (p : J → I) : (Pi.comap C p).Additive where
  map_add := rfl

instance additive_pi' {D : Type u'} [Category.{v'} D] [Preadditive D] (F : ∀ i, D ⥤ C i)
    [∀ i, (F i).Additive] : (Functor.pi' F).Additive where
  map_add := funext fun i ↦ (F i).map_add

end Preadditive

variable [∀ i, HasZeroMorphisms (C i)]

/-- Zero morphisms of an indexed product are defined componentwise. -/
instance hasZeroMorphisms : HasZeroMorphisms (∀ i, C i) where
  zero X Y := inferInstanceAs (Zero (∀ i, X i ⟶ Y i))
  comp_zero _ _ := funext fun _ ↦ comp_zero
  zero_comp _ {_ _} _ := funext fun _ ↦ zero_comp

@[simp]
theorem hom_zero_apply (X Y : ∀ i, C i) (i : I) : (0 : X ⟶ Y) i = 0 := (rfl)

instance preservesZeroMorphisms_eval (i : I) : (eval C i).PreservesZeroMorphisms where
  map_zero _ _ := rfl

-- `CategoryTheory.pi.hasLimit_of_hasLimit_comp_eval` does not apply: it asks for the index type `I`
-- and the shape of the limit to lie in the universe `v` of the morphisms.
private noncomputable def binaryBiproductData (X Y : ∀ i, C i)
    [∀ i, HasBinaryBiproduct (X i) (Y i)] : BinaryBiproductData X Y where
  bicone :=
    { pt := fun i ↦ X i ⊞ Y i
      fst := fun _ ↦ biprod.fst
      snd := fun _ ↦ biprod.snd
      inl := fun _ ↦ biprod.inl
      inr := fun _ ↦ biprod.inr
      inl_fst := funext fun _ ↦ biprod.inl_fst
      inl_snd := funext fun _ ↦ biprod.inl_snd
      inr_fst := funext fun _ ↦ biprod.inr_fst
      inr_snd := funext fun _ ↦ biprod.inr_snd }
  isBilimit :=
    { isLimit := BinaryFan.IsLimit.mk _ (fun f g i ↦ biprod.lift (f i) (g i))
        (fun _ _ ↦ funext fun _ ↦ biprod.lift_fst _ _)
        (fun _ _ ↦ funext fun _ ↦ biprod.lift_snd _ _)
        (fun _ _ _ hf hg ↦ funext fun i ↦ biprod.hom_ext _ _
          ((congrFun hf i).trans (biprod.lift_fst _ _).symm)
          ((congrFun hg i).trans (biprod.lift_snd _ _).symm))
      isColimit := BinaryCofan.IsColimit.mk _ (fun f g i ↦ biprod.desc (f i) (g i))
        (fun _ _ ↦ funext fun _ ↦ biprod.inl_desc _ _)
        (fun _ _ ↦ funext fun _ ↦ biprod.inr_desc _ _)
        (fun _ _ _ hf hg ↦ funext fun i ↦ biprod.hom_ext' _ _
          ((congrFun hf i).trans (biprod.inl_desc _ _).symm)
          ((congrFun hg i).trans (biprod.inr_desc _ _).symm)) }

/-- Two families admit a biproduct if their components do. -/
instance hasBinaryBiproduct (X Y : ∀ i, C i) [∀ i, HasBinaryBiproduct (X i) (Y i)] :
    HasBinaryBiproduct X Y :=
  .mk (binaryBiproductData X Y)

/-- An indexed product of categories with binary biproducts has binary biproducts. -/
instance hasBinaryBiproducts [∀ i, HasBinaryBiproducts (C i)] :
    HasBinaryBiproducts (∀ i, C i) where
  has_binary_biproduct X Y := hasBinaryBiproduct X Y

/-- A decomposition in the product amounts to a decomposition in every factor. -/
theorem nonempty_iso_biprod_iff (X Y Z : ∀ i, C i) [∀ i, HasBinaryBiproduct (Y i) (Z i)] :
    Nonempty (X ≅ Y ⊞ Z) ↔ ∀ i, Nonempty (X i ≅ Y i ⊞ Z i) := by
  let e : (fun i ↦ Y i ⊞ Z i) ≅ Y ⊞ Z :=
    biprod.uniqueUpToIso Y Z (binaryBiproductData Y Z).isBilimit
  constructor
  · rintro ⟨f⟩ i
    exact ⟨isoApp (f ≪≫ e.symm) i⟩
  · exact fun h ↦ ⟨(isoMk fun i ↦ (h i).some) ≪≫ e⟩

end CategoryTheory.Pi
