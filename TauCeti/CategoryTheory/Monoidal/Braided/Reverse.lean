/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Basic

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
* `TauCeti.ReverseBraided.equiv`: the underlying category equivalence, with identity unit and
  counit.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §XIII.1,
  p. 315: if `c` is a braiding, then so is its inverse.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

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

@[simp] lemma ofRev_obj_toRev_obj (X : C) :
    (ofRev C).obj ((toRev C).obj X) = X := rfl

@[simp] lemma ofRev_map_toRev_map {X Y : C} (f : X ⟶ Y) :
    (ofRev C).map ((toRev C).map f) = f := rfl

@[simp] lemma toRev_obj_ofRev_obj (X : ReverseBraided C) :
    (toRev C).obj ((ofRev C).obj X) = X := rfl

@[simp] lemma toRev_map_ofRev_map {X Y : ReverseBraided C} (f : X ⟶ Y) :
    (toRev C).map ((ofRev C).map f) = f := rfl

variable (C)

@[simp] lemma toRev_comp_ofRev : toRev C ⋙ ofRev C = 𝟭 C := rfl

@[simp] lemma ofRev_comp_toRev : ofRev C ⋙ toRev C = 𝟭 (ReverseBraided C) := rfl

/-- Reversing the braiding leaves the underlying category equivalent, with identity unit and
counit. -/
def equiv : C ≌ ReverseBraided C where
  functor := toRev C
  inverse := ofRev C
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.comp_id (𝟙 X)

@[simp] lemma equiv_functor : (equiv C).functor = toRev C := rfl

@[simp] lemma equiv_inverse : (equiv C).inverse = ofRev C := rfl

@[simp] lemma equiv_unitIso : (equiv C).unitIso = Iso.refl (𝟭 C) := rfl

@[simp] lemma equiv_counitIso : (equiv C).counitIso = Iso.refl (𝟭 (ReverseBraided C)) := rfl

variable {C}

@[simp] lemma equiv_unit_app (X : C) : (equiv C).unit.app X = 𝟙 X := rfl

@[simp] lemma equiv_unitInv_app (X : C) : (equiv C).unitInv.app X = 𝟙 X := rfl

@[simp] lemma equiv_counit_app (X : ReverseBraided C) : (equiv C).counit.app X = 𝟙 X := rfl

@[simp] lemma equiv_counitInv_app (X : ReverseBraided C) : (equiv C).counitInv.app X = 𝟙 X :=
  rfl

variable (C)

instance : (toRev C).IsEquivalence := (equiv C).isEquivalence_functor

instance : (ofRev C).IsEquivalence := (equiv C).isEquivalence_inverse

variable [MonoidalCategory C]

instance : MonoidalCategory (ReverseBraided C) := inferInstanceAs (MonoidalCategory C)

instance : (toRev C).Monoidal := inferInstanceAs (𝟭 C).Monoidal

instance : (ofRev C).Monoidal := inferInstanceAs (𝟭 C).Monoidal

@[simp] lemma toRev_obj_tensorObj (X Y : C) :
    (toRev C).obj (X ⊗ Y) = (toRev C).obj X ⊗ (toRev C).obj Y := rfl

@[simp] lemma toRev_obj_tensorUnit :
    (toRev C).obj (𝟙_ C) = 𝟙_ (ReverseBraided C) := rfl

@[simp] lemma ofRev_obj_tensorObj (X Y : ReverseBraided C) :
    (ofRev C).obj (X ⊗ Y) = (ofRev C).obj X ⊗ (ofRev C).obj Y := rfl

@[simp] lemma ofRev_obj_tensorUnit :
    (ofRev C).obj (𝟙_ (ReverseBraided C)) = 𝟙_ C := rfl

@[simp] lemma toRev_map_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (toRev C).map (f ⊗ₘ g) = (toRev C).map f ⊗ₘ (toRev C).map g := rfl

@[simp] lemma toRev_map_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (toRev C).map (X ◁ f) = (toRev C).obj X ◁ (toRev C).map f := rfl

@[simp] lemma toRev_map_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    (toRev C).map (f ▷ Z) = (toRev C).map f ▷ (toRev C).obj Z := rfl

@[simp] lemma ofRev_map_tensorHom {X₁ Y₁ X₂ Y₂ : ReverseBraided C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (ofRev C).map (f ⊗ₘ g) = (ofRev C).map f ⊗ₘ (ofRev C).map g := rfl

@[simp] lemma ofRev_map_whiskerLeft (X : ReverseBraided C) {Y Z : ReverseBraided C}
    (f : Y ⟶ Z) :
    (ofRev C).map (X ◁ f) = (ofRev C).obj X ◁ (ofRev C).map f := rfl

@[simp] lemma ofRev_map_whiskerRight {X Y : ReverseBraided C} (f : X ⟶ Y)
    (Z : ReverseBraided C) :
    (ofRev C).map (f ▷ Z) = (ofRev C).map f ▷ (ofRev C).obj Z := rfl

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

@[simp] lemma toRev_map_associator_hom (X Y Z : C) :
    (toRev C).map (α_ X Y Z).hom =
      (α_ ((toRev C).obj X) ((toRev C).obj Y) ((toRev C).obj Z)).hom := rfl

@[simp] lemma toRev_map_associator_inv (X Y Z : C) :
    (toRev C).map (α_ X Y Z).inv =
      (α_ ((toRev C).obj X) ((toRev C).obj Y) ((toRev C).obj Z)).inv := rfl

/-! The unitor lemmas below are not `@[simp]`. Mathlib's simp lemmas
`Functor.LaxMonoidal.left_unitality` and `Functor.LaxMonoidal.right_unitality` rewrite
`(λ_ (F.obj X)).hom` and `(ρ_ (F.obj X)).hom` back into terms containing `F.map (λ_ X).hom` and
`F.map (ρ_ X).hom`, and `Functor.OplaxMonoidal.left_unitality` and
`Functor.OplaxMonoidal.right_unitality` do the same for the inverses. As simp lemmas these would
therefore loop. Use them with `rw` or `simp only`. -/

lemma toRev_map_leftUnitor_hom (X : C) :
    (toRev C).map (λ_ X).hom = (λ_ ((toRev C).obj X)).hom := rfl

lemma toRev_map_leftUnitor_inv (X : C) :
    (toRev C).map (λ_ X).inv = (λ_ ((toRev C).obj X)).inv := rfl

lemma toRev_map_rightUnitor_hom (X : C) :
    (toRev C).map (ρ_ X).hom = (ρ_ ((toRev C).obj X)).hom := rfl

lemma toRev_map_rightUnitor_inv (X : C) :
    (toRev C).map (ρ_ X).inv = (ρ_ ((toRev C).obj X)).inv := rfl

@[simp] lemma ofRev_map_associator_hom (X Y Z : ReverseBraided C) :
    (ofRev C).map (α_ X Y Z).hom =
      (α_ ((ofRev C).obj X) ((ofRev C).obj Y) ((ofRev C).obj Z)).hom := rfl

@[simp] lemma ofRev_map_associator_inv (X Y Z : ReverseBraided C) :
    (ofRev C).map (α_ X Y Z).inv =
      (α_ ((ofRev C).obj X) ((ofRev C).obj Y) ((ofRev C).obj Z)).inv := rfl

lemma ofRev_map_leftUnitor_hom (X : ReverseBraided C) :
    (ofRev C).map (λ_ X).hom = (λ_ ((ofRev C).obj X)).hom := rfl

lemma ofRev_map_leftUnitor_inv (X : ReverseBraided C) :
    (ofRev C).map (λ_ X).inv = (λ_ ((ofRev C).obj X)).inv := rfl

lemma ofRev_map_rightUnitor_hom (X : ReverseBraided C) :
    (ofRev C).map (ρ_ X).hom = (ρ_ ((ofRev C).obj X)).hom := rfl

lemma ofRev_map_rightUnitor_inv (X : ReverseBraided C) :
    (ofRev C).map (ρ_ X).inv = (ρ_ ((ofRev C).obj X)).inv := rfl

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
  -- `toRev C`, its monoidal structure and the target braiding are definitionally the
  -- identity functor with its monoidal structure and Mathlib's `reverseBraiding C`.
  braided := (SymmetricCategory.equivReverseBraiding C).braided

/-- When `C` is symmetric, the identity functor `ReverseBraided C ⥤ C` is braided. -/
instance : (ofRev C).Braided where
  braided X Y := by
    -- The identity tensorator has equal source and target since the synonym keeps the tensor.
    simp only [ofRev_μ, ofRev_map_braiding_hom]
    have h := (SymmetricCategory.braiding_swap_eq_inv_braiding
      ((ofRev C).obj Y) ((ofRev C).obj X)).symm
    exact (Category.id_comp _).trans (h.trans (Category.comp_id _).symm)

/-- Reversing the braiding of a symmetric category is again symmetric. -/
instance : SymmetricCategory (ReverseBraided C) :=
  SymmetricCategory.ofFaithful (ofRev C)

end Symmetric

section Functoriality

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `F : C ⥤ D`, as a functor between the reverse braided categories. -/
def map (F : C ⥤ D) : ReverseBraided C ⥤ ReverseBraided D := F

@[simp]
lemma map_obj (F : C ⥤ D) (X : ReverseBraided C) :
    (map F).obj X = (toRev D).obj (F.obj ((ofRev C).obj X)) :=
  rfl

@[simp]
lemma map_map (F : C ⥤ D) {X Y : ReverseBraided C} (f : X ⟶ Y) :
    (map F).map f = (toRev D).map (F.map ((ofRev C).map f)) :=
  rfl

@[simp] lemma map_id : map (𝟭 C) = 𝟭 (ReverseBraided C) := rfl

@[simp] lemma map_comp {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (G : D ⥤ E) :
    map (F ⋙ G) = map F ⋙ map G := rfl

@[simp] lemma toRev_comp_map (F : C ⥤ D) : toRev C ⋙ map F = F ⋙ toRev D := rfl

@[simp] lemma map_comp_ofRev (F : C ⥤ D) : map F ⋙ ofRev D = ofRev C ⋙ F := rfl

variable [MonoidalCategory C] [MonoidalCategory D]

instance (F : C ⥤ D) [F.LaxMonoidal] : (map F).LaxMonoidal :=
  inferInstanceAs F.LaxMonoidal

instance (F : C ⥤ D) [F.OplaxMonoidal] : (map F).OplaxMonoidal :=
  inferInstanceAs F.OplaxMonoidal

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
lemma map_δ (F : C ⥤ D) [F.OplaxMonoidal] (X Y : ReverseBraided C) :
    Functor.OplaxMonoidal.δ (map F) X Y =
      (toRev D).map (Functor.OplaxMonoidal.δ F ((ofRev C).obj X) ((ofRev C).obj Y)) :=
  rfl

@[simp]
lemma map_η (F : C ⥤ D) [F.OplaxMonoidal] :
    Functor.OplaxMonoidal.η (map F) = (toRev D).map (Functor.OplaxMonoidal.η F) :=
  rfl

variable [BraidedCategory C] [BraidedCategory D]

instance (F : C ⥤ D) [F.LaxBraided] : (map F).LaxBraided where
  braided X Y := by
    simp only [map_μ, map_map, map_obj, ofRev_map_braiding_hom, braiding_toRev_hom]
    -- `toRev D` is the identity on arrows; the synonym keeps composition and tensor,
    -- so the image of the inverse-braiding identity is precisely this goal.
    exact congrArg (toRev D).map (Functor.LaxBraided.μ_comp_map_braiding_inv F _ _)

instance (F : C ⥤ D) [F.Braided] : (map F).Braided where
  braided := Functor.LaxBraided.braided (F := map F)

end Functoriality

section Involutive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

variable (C) in
/-- Two applications of the reverse functor preserve the original braiding. -/
instance : (toRev C ⋙ toRev (ReverseBraided C)).Braided where
  braided X Y := by
    have hμ (A B : C) : Functor.LaxMonoidal.μ (toRev C ⋙ toRev (ReverseBraided C)) A B =
        𝟙 _ := by
      rw [Functor.LaxMonoidal.comp_μ, toRev_μ, toRev_μ]
      -- The tensor objects and the maps on identity morphisms are unchanged by the synonym.
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    rw [hμ, hμ]
    simp only [Functor.comp_obj, Functor.comp_map, braiding_toRev_hom, braiding_toRev_inv]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

variable (C) in
/-- Two applications of the inverse reverse functor preserve the original braiding. -/
instance : (ofRev (ReverseBraided C) ⋙ ofRev C).Braided where
  braided X Y := by
    have hμ (A B : ReverseBraided (ReverseBraided C)) :
        Functor.LaxMonoidal.μ (ofRev (ReverseBraided C) ⋙ ofRev C) A B = 𝟙 _ := by
      rw [Functor.LaxMonoidal.comp_μ, ofRev_μ, ofRev_μ]
      -- Both inverse functors retain tensor objects and act as the identity on morphisms.
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    rw [hμ, hμ]
    have hbraiding := (congrArg (ofRev C).map
      (ofRev_map_braiding_hom (C := ReverseBraided C) X Y)).trans
        (ofRev_map_braiding_inv (C := C) ((ofRev (ReverseBraided C)).obj Y)
          ((ofRev (ReverseBraided C)).obj X))
    exact (Category.id_comp _).trans (hbraiding.trans (Category.comp_id _).symm)

end Involutive

end ReverseBraided

end TauCeti

end
