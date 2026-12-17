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
@[expose, implicit_reducible, simps functor_obj_left functor_obj_right functor_obj_hom
  functor_map_left functor_map_right inverse_obj_left inverse_obj_right inverse_obj_hom
  inverse_map_left inverse_map_right]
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

end CategoryTheory.Adjunction
