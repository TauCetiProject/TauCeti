/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Indexed products of preadditive categories

An indexed product `∀ i, C i` of preadditive categories is preadditive, with componentwise addition
of morphisms. Evaluation and reindexing are additive, and a functor into the product is
additive when its components are. Binary biproducts are computed componentwise.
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
theorem hom_zero_apply (X Y : ∀ i, C i) (i : I) : (0 : X ⟶ Y) i = 0 := (rfl)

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

-- `CategoryTheory.pi.hasLimit_of_hasLimit_comp_eval` does not apply: it asks for the index type `I`
-- and the shape of the limit to lie in the universe `v` of the morphisms.
/-- An indexed product of preadditive categories with binary biproducts has binary biproducts,
computed componentwise. -/
instance hasBinaryBiproducts [∀ i, HasBinaryBiproducts (C i)] :
    HasBinaryBiproducts (∀ i, C i) where
  has_binary_biproduct X Y := .mk
    { bicone :=
        { pt := fun i ↦ X i ⊞ Y i
          fst := fun _ ↦ biprod.fst
          snd := fun _ ↦ biprod.snd
          inl := fun _ ↦ biprod.inl
          inr := fun _ ↦ biprod.inr }
      isBilimit := isBinaryBilimitOfTotal _ <| funext fun _ ↦ biprod.total }

variable [∀ i, HasBinaryBiproducts (C i)]

/-- A decomposition in the product amounts to a decomposition in every factor. -/
theorem nonempty_iso_biprod_iff (X Y Z : ∀ i, C i) :
    Nonempty (X ≅ Y ⊞ Z) ↔ ∀ i, Nonempty (X i ≅ Y i ⊞ Z i) := by
  have (i : I) := preservesBinaryBiproducts_of_preservesBiproducts (eval C i)
  constructor
  · rintro ⟨e⟩ i
    exact ⟨isoApp e i ≪≫ (eval C i).mapBiprod Y Z⟩
  · intro h
    exact ⟨isoMk fun i ↦ (h i).some ≪≫ ((eval C i).mapBiprod Y Z).symm⟩

end Preadditive

end CategoryTheory.Pi
