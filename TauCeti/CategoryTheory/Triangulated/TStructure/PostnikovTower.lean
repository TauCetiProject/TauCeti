/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.ETrunc

/-!
# Postnikov towers of a t-structure

For a t-structure on a pretriangulated category, `postnikovTower` is the functor to the
category of towers that sends `X` to its lower truncations at `-n`. The comparison after truncating
any later stage at the earlier bound is an isomorphism. This gives the diagram in the
homotopy category when the t-structure comes from a stable ∞-category.

## References

* Bhatt and Scholze, *The pro-étale topology for schemes*, Definition 3.3.1.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- For integer bounds `a ≤ b`, truncating the unit at `a` gives a left inverse to the
comparison from the iterated truncation to the truncation at `b`. -/
@[reassoc (attr := simp)]
lemma descTruncGE_natTransTruncGEOfLE_app_truncGE_map_truncGEπ_app
    (a b : ℤ) (hab : a ≤ b) (X : C) :
    t.descTruncGE ((t.natTransTruncGEOfLE a b hab).app X) b ≫
      (t.truncGE b).map ((t.truncGEπ a).app X) = 𝟙 _ := by
  apply t.from_truncGE_obj_ext (n := b) (X := (t.truncGE a).obj X)
  rw [← Category.assoc, t.π_descTruncGE ((t.natTransTruncGEOfLE a b hab).app X) b,
    Category.comp_id]
  have _ := t.isGE_truncGE_obj ((t.truncGE a).obj X) b a hab
  apply t.from_truncGE_obj_ext (n := a) (X := X)
  rw [← Category.assoc, t.π_natTransTruncGEOfLE_app a b hab X]
  exact t.truncGEπ_naturality b ((t.truncGEπ a).app X)

/-- Truncating the unit at `a` also gives a right inverse to the comparison at `b`. -/
@[reassoc (attr := simp)]
lemma truncGE_map_truncGEπ_app_descTruncGE_natTransTruncGEOfLE_app
    (a b : ℤ) (hab : a ≤ b) (X : C) :
    (t.truncGE b).map ((t.truncGEπ a).app X) ≫
      t.descTruncGE ((t.natTransTruncGEOfLE a b hab).app X) b = 𝟙 _ := by
  apply t.from_truncGE_obj_ext (n := b) (X := X)
  rw [← Category.assoc, t.truncGEπ_naturality, Category.assoc, t.π_descTruncGE]
  exact (t.π_natTransTruncGEOfLE_app a b hab X).trans (Category.comp_id _).symm

/-- Truncating the canonical transition at the larger bound gives an isomorphism. -/
instance isIso_descTruncGE_natTransTruncGEOfLE_app (a b : ℤ) (hab : a ≤ b) (X : C) :
    IsIso (t.descTruncGE ((t.natTransTruncGEOfLE a b hab).app X) b) :=
  ⟨⟨(t.truncGE b).map ((t.truncGEπ a).app X),
    t.descTruncGE_natTransTruncGEOfLE_app_truncGE_map_truncGEπ_app a b hab X,
    t.truncGE_map_truncGEπ_app_descTruncGE_natTransTruncGEOfLE_app a b hab X⟩⟩

/-- The functor sending an object to its tower of lower truncations at the bounds `-n`. -/
-- Expose the object formula to type the transition and comparison maps below.
@[expose] noncomputable def postnikovTower : C ⥤ ℕᵒᵖ ⥤ C :=
  let F : ℕᵒᵖ ⥤ EInt :=
    { obj := fun n => ((-(n.unop : ℤ) : ℤ) : EInt)
      map := fun f => homOfLE (WithBotTop.coe_le_coe.mpr
        (neg_le_neg (Nat.cast_le.mpr (leOfHom f.unop)))) }
  (F ⋙ t.eTruncGE).flip

/-- Stage `n` is the truncation in degrees at least `-n`. -/
@[simp]
lemma postnikovTower_obj_obj (X : C) (n : ℕᵒᵖ) :
    (t.postnikovTower.obj X).obj n = (t.truncGE (-(n.unop : ℤ))).obj X := (rfl)

/-- Each transition is the canonical map between the two truncations. -/
@[simp]
lemma postnikovTower_obj_map (X : C) {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (t.postnikovTower.obj X).map f =
      (t.natTransTruncGEOfLE _ _
        (neg_le_neg (Nat.cast_le.mpr (leOfHom f.unop)))).app X := (rfl)

/-- A morphism acts on each stage by truncation. -/
@[simp]
lemma postnikovTower_map_app {X Y : C} (f : X ⟶ Y) (n : ℕᵒᵖ) :
    (t.postnikovTower.map f).app n = (t.truncGE (-(n.unop : ℤ))).map f := (rfl)

/-- The term at stage `n` has lower bound `-n`. -/
instance isGE_postnikovTower_obj_obj (X : C) (n : ℕᵒᵖ) :
    t.IsGE ((t.postnikovTower.obj X).obj n) (-(n.unop : ℤ)) :=
  t.isGE_truncGE_obj X _ _ le_rfl

/-- Each transition factors through truncation at the target bound by an isomorphism. -/
instance isIso_descTruncGE_postnikovTower_obj_map (X : C) {m n : ℕᵒᵖ} (f : m ⟶ n) :
    IsIso (t.descTruncGE ((t.postnikovTower.obj X).map f) (-(n.unop : ℤ))) := by
  rw [t.postnikovTower_obj_map]
  exact t.isIso_descTruncGE_natTransTruncGEOfLE_app _ _ _ X

end CategoryTheory.Triangulated.TStructure
