/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The reverse of a braided category

The inverse `(β_ Y X)⁻¹ : X ⊗ Y ≅ Y ⊗ X` of a braiding is again a braiding (Mathlib's
`CategoryTheory.reverseBraiding`). Since a type carries one `BraidedCategory` instance, this file
introduces the type synonym `TauCeti.ReverseBraided C` of a braided category `C`: the same monoidal
category, with the reverse braiding. Neither the arrows nor the order of the tensor factors are
reversed, unlike for Mathlib's opposite `Cᵒᵖ` and monoidal opposite `Cᴹᵒᵖ`.

The identity functors `TauCeti.ReverseBraided.toRev C : C ⥤ ReverseBraided C` and
`TauCeti.ReverseBraided.ofRev C : ReverseBraided C ⥤ C` are monoidal, with identity unit and
tensorator, and are braided when `C` is symmetric. A (lax) braided functor `F : C ⥤ D` induces a
(lax) braided functor `TauCeti.ReverseBraided.map F : ReverseBraided C ⥤ ReverseBraided D`, and
reversing twice gives back the braiding of `C`.

## Main declarations

* `TauCeti.ReverseBraided`: a braided category with the reverse braiding;
* `TauCeti.ReverseBraided.braiding_toRev_hom`, `TauCeti.ReverseBraided.ofRev_map_braiding_hom`
  and their `inv` forms: its braiding, read through the identity functors;
* `TauCeti.ReverseBraided.toRev` and `TauCeti.ReverseBraided.ofRev`: the monoidal identity
  functors, braided when `C` is symmetric;
* `TauCeti.ReverseBraided.map`: the lax braided, respectively braided, functor induced by a lax
  braided, respectively braided, functor, through
  `CategoryTheory.Functor.LaxBraided.μ_comp_map_braiding_inv`;
* `TauCeti.ReverseBraided.toRevRev`: the braided identity functor
  `C ⥤ ReverseBraided (ReverseBraided C)`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §XIII.1,
  p. 315: if `c` is a braiding, then so is its inverse.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

universe v₁ v₂ u₁ u₂

namespace TauCeti

/-- A braided category `C` with the reverse braiding `(β_ Y X)⁻¹ : X ⊗ Y ≅ Y ⊗ X`. -/
def ReverseBraided (C : Type u₁) : Type u₁ := C

namespace ReverseBraided

section Monoidal

variable (C : Type u₁) [Category.{v₁} C]

instance : Category.{v₁} (ReverseBraided C) := inferInstanceAs (Category C)

/-- The identity functor from `C` to `ReverseBraided C`. -/
def toRev : C ⥤ ReverseBraided C := 𝟭 C

/-- The identity functor from `ReverseBraided C` to `C`. -/
def ofRev : ReverseBraided C ⥤ C := 𝟭 C

variable {C}

lemma toRev_obj (X : C) : (toRev C).obj X = X := rfl

lemma toRev_map {X Y : C} (f : X ⟶ Y) : (toRev C).map f = f := rfl

lemma ofRev_obj (X : ReverseBraided C) : (ofRev C).obj X = X := rfl

lemma ofRev_map {X Y : ReverseBraided C} (f : X ⟶ Y) : (ofRev C).map f = f := rfl

variable (C) [MonoidalCategory C]

instance : MonoidalCategory (ReverseBraided C) := inferInstanceAs (MonoidalCategory C)

instance : (toRev C).Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (ofRev C).Monoidal := inferInstanceAs (𝟭 C).Monoidal

@[simp] lemma toRev_ε : Functor.LaxMonoidal.ε (toRev C) = 𝟙 _ := rfl
@[simp] lemma toRev_η : Functor.OplaxMonoidal.η (toRev C) = 𝟙 _ := rfl
@[simp] lemma ofRev_ε : Functor.LaxMonoidal.ε (ofRev C) = 𝟙 _ := rfl
@[simp] lemma ofRev_η : Functor.OplaxMonoidal.η (ofRev C) = 𝟙 _ := rfl

variable {C}

@[simp] lemma toRev_μ (X Y : C) : Functor.LaxMonoidal.μ (toRev C) X Y = 𝟙 _ := rfl
@[simp] lemma toRev_δ (X Y : C) : Functor.OplaxMonoidal.δ (toRev C) X Y = 𝟙 _ := rfl
@[simp] lemma ofRev_μ (X Y : ReverseBraided C) : Functor.LaxMonoidal.μ (ofRev C) X Y = 𝟙 _ :=
  rfl
@[simp] lemma ofRev_δ (X Y : ReverseBraided C) : Functor.OplaxMonoidal.δ (ofRev C) X Y = 𝟙 _ :=
  rfl

end Monoidal

section Braided

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

instance : BraidedCategory (ReverseBraided C) := reverseBraiding C

variable {C}

/-- The braiding of `ReverseBraided C` is the inverse of the braiding of `C` in the other
order. -/
@[simp]
lemma braiding_toRev_hom (X Y : C) :
    (β_ ((toRev C).obj X) ((toRev C).obj Y)).hom = (toRev C).map (β_ Y X).inv :=
  rfl

/-- The inverse braiding of `ReverseBraided C` is the braiding of `C` in the other order. -/
@[simp]
lemma braiding_toRev_inv (X Y : C) :
    (β_ ((toRev C).obj X) ((toRev C).obj Y)).inv = (toRev C).map (β_ Y X).hom :=
  rfl

/-- The braiding of `ReverseBraided C`, read in `C`. -/
@[simp]
lemma ofRev_map_braiding_hom (X Y : ReverseBraided C) :
    (ofRev C).map (β_ X Y).hom = (β_ ((ofRev C).obj Y) ((ofRev C).obj X)).inv :=
  rfl

/-- The inverse braiding of `ReverseBraided C`, read in `C`. -/
@[simp]
lemma ofRev_map_braiding_inv (X Y : ReverseBraided C) :
    (ofRev C).map (β_ X Y).inv = (β_ ((ofRev C).obj Y) ((ofRev C).obj X)).hom :=
  rfl

end Braided

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- When `C` is symmetric, the identity functor `C ⥤ ReverseBraided C` is braided. -/
instance : (toRev C).Braided where
  braided X Y := by
    simp only [toRev_μ, toRev_map, braiding_toRev_hom]
    exact (Category.id_comp _).trans
      ((SymmetricCategory.braiding_swap_eq_inv_braiding Y X).trans (Category.comp_id _).symm)

/-- When `C` is symmetric, the identity functor `ReverseBraided C ⥤ C` is braided. -/
instance : (ofRev C).Braided where
  braided X Y := by
    simp only [ofRev_μ, ofRev_map_braiding_hom]
    exact (Category.id_comp _).trans
      ((SymmetricCategory.braiding_swap_eq_inv_braiding _ _).symm.trans (Category.comp_id _).symm)

end Symmetric

section Functoriality

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `F : C ⥤ D`, as a functor between the reverse braided categories. -/
def map (F : C ⥤ D) : ReverseBraided C ⥤ ReverseBraided D := F

lemma map_obj (F : C ⥤ D) (X : ReverseBraided C) :
    (map F).obj X = (toRev D).obj (F.obj ((ofRev C).obj X)) :=
  rfl

lemma map_map (F : C ⥤ D) {X Y : ReverseBraided C} (f : X ⟶ Y) :
    (map F).map f = (toRev D).map (F.map ((ofRev C).map f)) :=
  rfl

variable [MonoidalCategory C] [MonoidalCategory D]

instance (F : C ⥤ D) [F.LaxMonoidal] : (map F).LaxMonoidal :=
  inferInstanceAs F.LaxMonoidal

instance (F : C ⥤ D) [F.Monoidal] : (map F).Monoidal :=
  inferInstanceAs F.Monoidal

@[simp]
lemma map_μ (F : C ⥤ D) [F.LaxMonoidal] (X Y : ReverseBraided C) :
    Functor.LaxMonoidal.μ (map F) X Y =
      (toRev D).map (Functor.LaxMonoidal.μ F ((ofRev C).obj X) ((ofRev C).obj Y)) :=
  rfl

@[simp]
lemma map_ε (F : C ⥤ D) [F.LaxMonoidal] :
    Functor.LaxMonoidal.ε (map F) = (toRev D).map (Functor.LaxMonoidal.ε F) :=
  rfl

@[simp]
lemma map_δ (F : C ⥤ D) [F.Monoidal] (X Y : ReverseBraided C) :
    Functor.OplaxMonoidal.δ (map F) X Y =
      (toRev D).map (Functor.OplaxMonoidal.δ F ((ofRev C).obj X) ((ofRev C).obj Y)) :=
  rfl

@[simp]
lemma map_η (F : C ⥤ D) [F.Monoidal] :
    Functor.OplaxMonoidal.η (map F) = (toRev D).map (Functor.OplaxMonoidal.η F) :=
  rfl

variable [BraidedCategory C] [BraidedCategory D]

/-- A lax braided functor preserves the inverse braidings in the other order. -/
@[reassoc]
lemma _root_.CategoryTheory.Functor.LaxBraided.μ_comp_map_braiding_inv (F : C ⥤ D)
    [F.LaxBraided] (X Y : C) :
    Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ Y X).inv =
      (β_ (F.obj Y) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Y X := by
  rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← F.map_comp, Iso.hom_inv_id,
    F.map_id, Category.comp_id]

instance (F : C ⥤ D) [F.LaxBraided] : (map F).LaxBraided where
  braided X Y := by
    simp only [map_μ, map_map, map_obj, ofRev_map_braiding_hom, braiding_toRev_hom, toRev_map]
    exact Functor.LaxBraided.μ_comp_map_braiding_inv F _ _

instance (F : C ⥤ D) [F.Braided] : (map F).Braided where
  braided X Y := by
    simp only [map_μ, map_map, map_obj, ofRev_map_braiding_hom, braiding_toRev_hom, toRev_map]
    exact Functor.LaxBraided.μ_comp_map_braiding_inv F _ _

end Functoriality

section Involutive

variable (C : Type u₁) [Category.{v₁} C]

/-- The identity functor from `C` to `ReverseBraided (ReverseBraided C)`. -/
def toRevRev : C ⥤ ReverseBraided (ReverseBraided C) := 𝟭 C

lemma toRevRev_obj (X : C) : (toRevRev C).obj X = X := rfl

lemma toRevRev_map {X Y : C} (f : X ⟶ Y) : (toRevRev C).map f = f := rfl

variable [MonoidalCategory C]

instance : (toRevRev C).Monoidal := inferInstanceAs (𝟭 C).Monoidal

@[simp] lemma toRevRev_ε : Functor.LaxMonoidal.ε (toRevRev C) = 𝟙 _ := rfl

@[simp] lemma toRevRev_η : Functor.OplaxMonoidal.η (toRevRev C) = 𝟙 _ := rfl

variable {C} in
@[simp] lemma toRevRev_μ (X Y : C) : Functor.LaxMonoidal.μ (toRevRev C) X Y = 𝟙 _ := rfl

variable {C} in
@[simp] lemma toRevRev_δ (X Y : C) : Functor.OplaxMonoidal.δ (toRevRev C) X Y = 𝟙 _ := rfl

variable {C} in
/-- The braiding of `ReverseBraided (ReverseBraided C)` is the braiding of `C`. -/
lemma braiding_toRevRev_hom [BraidedCategory C] (X Y : C) :
    (β_ ((toRevRev C).obj X) ((toRevRev C).obj Y)).hom = (toRevRev C).map (β_ X Y).hom :=
  rfl

variable [BraidedCategory C]

/-- Reversing the braiding twice gives back the braiding: the identity functor
`C ⥤ ReverseBraided (ReverseBraided C)` is braided. -/
instance : (toRevRev C).Braided where
  braided X Y := by
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end Involutive

end ReverseBraided

end TauCeti

end
