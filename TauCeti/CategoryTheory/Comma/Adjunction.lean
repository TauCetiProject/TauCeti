/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.Basic

/-!
# Transposing the structure map of a comma object

For an adjunction `G ⊣ F`, an arrow `Z ⟶ F.obj X` may equally be specified by
an arrow `G.obj Z ⟶ X`. Naturality identifies the commutative squares in
these two descriptions, leaving the maps at both endpoints unchanged.
-/

public section

namespace CategoryTheory.Adjunction

variable {A B : Type*} [Category* A] [Category* B] {G : B ⥤ A} {F : A ⥤ B}

/-- Transpose the structure map across an adjunction, fixing both endpoints. -/
def commaEquivalence (adj : G ⊣ F) : Comma (𝟭 B) F ≌ Comma G (𝟭 A) where
  functor :=
    { obj X := ⟨X.left, X.right, (adj.homEquiv _ _).symm X.hom⟩
      map {X Y} f :=
        ⟨f.left, f.right, adj.homEquiv_naturality_right_square f.left Y.hom X.hom f.right f.w⟩
      map_id _ := by ext <;> rfl
      map_comp _ _ := by ext <;> rfl }
  inverse :=
    { obj X := ⟨X.left, X.right, adj.homEquiv _ _ X.hom⟩
      map {X Y} f :=
        ⟨f.left, f.right, adj.homEquiv_naturality_left_square f.left Y.hom X.hom f.right f.w⟩
      map_id _ := by ext <;> rfl
      map_comp _ _ := by ext <;> rfl }
  unitIso := NatIso.ofComponents (fun X ↦ Comma.isoMk (Iso.refl _) (Iso.refl _) (by simp))
    (by intros; ext <;> simp)
  counitIso := NatIso.ofComponents (fun X ↦ Comma.isoMk (Iso.refl _) (Iso.refl _) (by simp))
    (by intros; ext <;> simp)
  functor_unitIso_comp _ := by ext <;> simp

variable (adj : G ⊣ F)

/-- The forward transpose applies the inverse hom equivalence to the structure map. -/
theorem commaEquivalence_functor_obj (X : Comma (𝟭 B) F) :
    adj.commaEquivalence.functor.obj X =
      ⟨X.left, X.right, (adj.homEquiv _ _).symm X.hom⟩ :=
  (rfl)

/-- The reverse transpose applies the hom equivalence to the structure map. -/
theorem commaEquivalence_inverse_obj (Y : Comma G (𝟭 A)) :
    adj.commaEquivalence.inverse.obj Y =
      ⟨Y.left, Y.right, adj.homEquiv _ _ Y.hom⟩ :=
  (rfl)

/-- The forward transpose preserves the left endpoint. -/
@[simp]
theorem commaEquivalence_functor_obj_left (X : Comma (𝟭 B) F) :
    (adj.commaEquivalence.functor.obj X).left = X.left := by
  rw [commaEquivalence_functor_obj]

/-- The forward transpose preserves the right endpoint. -/
@[simp]
theorem commaEquivalence_functor_obj_right (X : Comma (𝟭 B) F) :
    (adj.commaEquivalence.functor.obj X).right = X.right := by
  rw [commaEquivalence_functor_obj]

/-- The reverse transpose preserves the left endpoint. -/
@[simp]
theorem commaEquivalence_inverse_obj_left (X : Comma G (𝟭 A)) :
    (adj.commaEquivalence.inverse.obj X).left = X.left := by
  rw [commaEquivalence_inverse_obj]

/-- The reverse transpose preserves the right endpoint. -/
@[simp]
theorem commaEquivalence_inverse_obj_right (X : Comma G (𝟭 A)) :
    (adj.commaEquivalence.inverse.obj X).right = X.right := by
  rw [commaEquivalence_inverse_obj]

-- The endpoints are propositionally identified outside this module, so transport the
-- transposed map along the same endpoint equations used for commutative squares.
/-- The forward transpose takes the adjoint of the structure map. -/
@[simp]
theorem commaEquivalence_functor_obj_hom (X : Comma (𝟭 B) F) :
    (adj.commaEquivalence.functor.obj X).hom =
      eqToHom (congrArg G.obj (adj.commaEquivalence_functor_obj_left X)) ≫
        (adj.homEquiv X.left X.right).symm X.hom ≫
        eqToHom (adj.commaEquivalence_functor_obj_right X).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

/-- The reverse transpose recovers the structure map by adjunction. -/
@[simp]
theorem commaEquivalence_inverse_obj_hom (Y : Comma G (𝟭 A)) :
    (adj.commaEquivalence.inverse.obj Y).hom =
      eqToHom (adj.commaEquivalence_inverse_obj_left Y) ≫
        adj.homEquiv Y.left Y.right Y.hom ≫
        eqToHom (congrArg F.obj (adj.commaEquivalence_inverse_obj_right Y)).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

-- Transposition only changes the proof that a square commutes. Its two components
-- agree definitionally here, and the endpoint equations transport them in other modules.
/-- The forward transpose preserves the left component of a commutative square. -/
@[simp]
theorem commaEquivalence_functor_map_left {X Y : Comma (𝟭 B) F} (f : X ⟶ Y) :
    (adj.commaEquivalence.functor.map f).left =
      eqToHom (adj.commaEquivalence_functor_obj_left X) ≫ f.left ≫
        eqToHom (adj.commaEquivalence_functor_obj_left Y).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

/-- The forward transpose preserves the right component of a commutative square. -/
@[simp]
theorem commaEquivalence_functor_map_right {X Y : Comma (𝟭 B) F} (f : X ⟶ Y) :
    (adj.commaEquivalence.functor.map f).right =
      eqToHom (adj.commaEquivalence_functor_obj_right X) ≫ f.right ≫
        eqToHom (adj.commaEquivalence_functor_obj_right Y).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

/-- The reverse transpose preserves the left component of a commutative square. -/
@[simp]
theorem commaEquivalence_inverse_map_left {X Y : Comma G (𝟭 A)} (f : X ⟶ Y) :
    (adj.commaEquivalence.inverse.map f).left =
      eqToHom (adj.commaEquivalence_inverse_obj_left X) ≫ f.left ≫
        eqToHom (adj.commaEquivalence_inverse_obj_left Y).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

/-- The reverse transpose preserves the right component of a commutative square. -/
@[simp]
theorem commaEquivalence_inverse_map_right {X Y : Comma G (𝟭 A)} (f : X ⟶ Y) :
    (adj.commaEquivalence.inverse.map f).right =
      eqToHom (adj.commaEquivalence_inverse_obj_right X) ≫ f.right ≫
        eqToHom (adj.commaEquivalence_inverse_obj_right Y).symm :=
  (conj_eqToHom_iff_heq' _ _ _ _).mpr HEq.rfl

end CategoryTheory.Adjunction
