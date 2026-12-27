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
* `TauCeti.ReverseBraided.equiv`: the underlying category equivalence.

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

/-- Reversing the braiding leaves the underlying category equivalent. -/
def equiv : C ≌ ReverseBraided C :=
  CategoryTheory.Equivalence.mk (toRev C) (ofRev C) (Iso.refl _) (Iso.refl _)

@[simp] lemma equiv_functor : (equiv C).functor = toRev C := rfl

@[simp] lemma equiv_inverse : (equiv C).inverse = ofRev C := rfl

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

/-- Reversing the braiding of a symmetric category is again symmetric. -/
instance : SymmetricCategory (ReverseBraided C) := by
  let source : SymmetricCategory C := inferInstance
  letI : BraidedCategory C := source.toBraidedCategory
  let b (X Y : C) : X ⊗ Y ≅ Y ⊗ X :=
    @braiding C _ _ source.toBraidedCategory X Y
  let rev : BraidedCategory C := reverseBraiding C
  let reverse : BraidedCategory (ReverseBraided C) := {
    braiding X Y := rev.braiding (X : C) (Y : C)
    braiding_naturality_right X {_ _} f := rev.braiding_naturality_right (X : C) f
    braiding_naturality_left {_ _} f Z := rev.braiding_naturality_left f (Z : C)
    hexagon_forward X Y Z := rev.hexagon_forward (X : C) (Y : C) (Z : C)
    hexagon_reverse X Y Z := rev.hexagon_reverse (X : C) (Y : C) (Z : C) }
  have reverseSymmetry (X Y : ReverseBraided C) :
      (reverse.braiding X Y).hom ≫ (reverse.braiding Y X).hom = 𝟙 (X ⊗ Y) := by
    change (b (Y : C) (X : C)).inv ≫ (b (X : C) (Y : C)).inv = 𝟙 _
    have h : (b (X : C) (Y : C)).inv = (b (Y : C) (X : C)).hom :=
      (Iso.inv_ext' (source.symmetry (X : C) (Y : C))).symm
    exact (congrArg (fun f ↦ (b (Y : C) (X : C)).inv ≫ f) h).trans
      (b (Y : C) (X : C)).inv_hom_id
  exact { toBraidedCategory := reverse, symmetry := reverseSymmetry }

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
      -- Both forward functors are identity on morphisms of the unchanged tensor category.
      change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    rw [hμ, hμ]
    -- The two component braiding formulas and functor composition compute this braiding.
    exact (Category.id_comp _).trans (Category.comp_id _).symm

variable (C) in
/-- Two applications of the inverse reverse functor preserve the original braiding. -/
instance : (ofRev (ReverseBraided C) ⋙ ofRev C).Braided where
  braided := Functor.LaxBraided.braided (F := toRev C ⋙ toRev (ReverseBraided C))

end Involutive

end ReverseBraided

end TauCeti

end
