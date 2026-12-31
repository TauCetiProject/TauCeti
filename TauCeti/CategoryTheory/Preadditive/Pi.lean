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
of morphisms. The evaluation functors are additive, a functor into the product is additive when its
components are, and binary biproducts are computed componentwise. With these instances the general
results on biproducts apply to families of objects.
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

end Preadditive

end CategoryTheory.Pi
