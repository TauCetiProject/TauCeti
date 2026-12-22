/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Adjunctions on hom-categories

Postcomposition with the two arrows of a bicategorical adjunction gives an
ordinary adjunction on each hom-category. Its hom-set equivalence is Mathlib's
`Bicategory.Adjunction.homEquiv₂`; its unit and counit insert the original unit
and counit by whiskering. In particular this constructs ordinary (co)monads on
hom-categories from a specified bicategorical adjunction.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f : a ⟶ b} {g : b ⟶ a}

/-- Transposition along `adj` is natural in its source: precomposing with a 2-morphism before
transposing is the same as whiskering by the left adjoint afterwards. -/
theorem homEquiv₂_naturality_left_symm (adj : f ⊣ g) {c : B} {X' X : c ⟶ a} {Y : c ⟶ b}
    (α : X' ⟶ X) (β : X ⟶ Y ≫ g) :
    adj.homEquiv₂.symm (α ≫ β) = α ▷ f ≫ adj.homEquiv₂.symm β := by
  simp [homEquiv₂_symm_apply]

/-- Transposition along `adj` is natural in its target: postcomposing with a 2-morphism before
transposing is the same as whiskering by the right adjoint afterwards. -/
theorem homEquiv₂_naturality_right (adj : f ⊣ g) {c : B} {X : c ⟶ a} {Y Y' : c ⟶ b}
    (α : X ≫ f ⟶ Y) (β : Y ⟶ Y') :
    adj.homEquiv₂ (α ≫ β) = adj.homEquiv₂ α ≫ β ▷ g := by
  simp [homEquiv₂_apply]

/-- Postcomposition with adjoint arrows is an adjoint pair of functors between
hom-categories. -/
def postcomp (adj : f ⊣ g) (c : B) :
    CategoryTheory.Adjunction (Bicategory.postcomp c f) (Bicategory.postcomp c g) :=
  CategoryTheory.Adjunction.mkOfHomEquiv {
    homEquiv _ _ := adj.homEquiv₂
    homEquiv_naturality_left_symm α β := adj.homEquiv₂_naturality_left_symm α β
    homEquiv_naturality_right α β := adj.homEquiv₂_naturality_right α β }

/-- The hom-category adjunction uses the original bicategorical transpose. -/
@[simp]
theorem postcomp_homEquiv (adj : f ⊣ g) (c : B) (p : c ⟶ a) (q : c ⟶ b) :
    (adj.postcomp c).homEquiv p q = adj.homEquiv₂ :=
  congrFun (congrFun (CategoryTheory.Adjunction.mkOfHomEquiv_homEquiv _) p) q

/-- The unit inserts the bicategorical unit after the input arrow. -/
@[simp]
theorem postcomp_unit_app (adj : f ⊣ g) (c : B) (p : c ⟶ a) :
    (adj.postcomp c).unit.app p =
      (ρ_ p).inv ≫ p ◁ adj.unit ≫ (α_ p f g).inv := by
  rw [← CategoryTheory.Adjunction.homEquiv_id, postcomp_homEquiv]
  -- The identity is indexed by the object map of postcomposition.
  erw [homEquiv₂_apply]
  erw [id_whiskerRight]
  erw [Category.comp_id]
  rfl

/-- The counit deletes the bicategorical counit after the input arrow. -/
@[simp]
theorem postcomp_counit_app (adj : f ⊣ g) (c : B) (q : c ⟶ b) :
    (adj.postcomp c).counit.app q =
      (α_ q g f).hom ≫ q ◁ adj.counit ≫ (ρ_ q).hom := by
  rw [← CategoryTheory.Adjunction.homEquiv_symm_id, postcomp_homEquiv]
  -- The identity is indexed by the object map of postcomposition.
  erw [homEquiv₂_symm_apply]
  erw [id_whiskerRight]
  erw [Category.id_comp]

end CategoryTheory.Bicategory.Adjunction
