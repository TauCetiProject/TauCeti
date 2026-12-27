/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Postnikov towers of a t-structure

For a t-structure on a pretriangulated category, `postnikovTower` sends an object to the
inverse system of its truncations in degrees at least `-n`. The comparison after truncating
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

/-- The inverse system of lower truncations, with the canonical maps for increasing bounds. -/
-- The object formula must be visible to type the transition and comparison maps
-- in postnikovTower_map and isIso_descTruncGE_postnikovTower_map.
@[expose] noncomputable def postnikovTower (X : C) : ℕᵒᵖ ⥤ C where
  obj n := (t.truncGE (-(n.unop : ℤ))).obj X
  map f := (t.natTransTruncGEOfLE _ _
    (neg_le_neg (Nat.cast_le.mpr (leOfHom f.unop)))).app X
  map_id _ := t.natTransTruncGEOfLE_refl_app _ X
  map_comp _ _ := (t.natTransTruncGEOfLE_trans_app _ _ _ _ _ X).symm

/-- Stage `n` is the truncation in degrees at least `-n`. -/
@[simp]
lemma postnikovTower_obj (X : C) (n : ℕᵒᵖ) :
    (t.postnikovTower X).obj n = (t.truncGE (-(n.unop : ℤ))).obj X := (rfl)

/-- Each transition is the canonical map between the two truncations. -/
@[simp]
lemma postnikovTower_map (X : C) {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (t.postnikovTower X).map f =
      (t.natTransTruncGEOfLE _ _
        (neg_le_neg (Nat.cast_le.mpr (leOfHom f.unop)))).app X := (rfl)

-- simp already reduces the composite using postnikovTower_map and π_natTransTruncGEOfLE_app.
/-- The truncation units are compatible with the transitions. -/
@[reassoc]
lemma truncGEπ_app_postnikovTower_map (X : C) {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (t.truncGEπ (-(m.unop : ℤ))).app X ≫ (t.postnikovTower X).map f =
      (t.truncGEπ (-(n.unop : ℤ))).app X :=
  t.π_natTransTruncGEOfLE_app _ _ _ X

/-- The term at stage `n` has lower bound `-n`. -/
instance isGE_postnikovTower_obj (X : C) (n : ℕᵒᵖ) :
    t.IsGE ((t.postnikovTower X).obj n) (-(n.unop : ℤ)) :=
  t.isGE_truncGE_obj X _ _ le_rfl

/-- The transition from stage `m` to stage `n` factors through truncation at `-n`
by an isomorphism. -/
instance isIso_descTruncGE_postnikovTower_map [IsTriangulated C] (X : C) {m n : ℕᵒᵖ} (f : m ⟶ n) :
    IsIso (t.descTruncGE ((t.postnikovTower X).map f) (-(n.unop : ℤ))) := by
  let a := -(m.unop : ℤ)
  let b := -(n.unop : ℤ)
  have hab : a ≤ b := neg_le_neg (Nat.cast_le.mpr (leOfHom f.unop))
  have : IsIso ((t.truncGE b).map ((t.truncGEπ a).app X)) :=
    t.isIso_truncGE_map_truncGEπ_app b a hab X
  have h : (t.truncGE b).map ((t.truncGEπ a).app X) ≫
      t.descTruncGE ((t.natTransTruncGEOfLE a b hab).app X) b = 𝟙 _ := by
    apply t.from_truncGE_obj_ext (n := b) (X := X)
    rw [← Category.assoc, t.truncGEπ_naturality, Category.assoc, t.π_descTruncGE]
    exact (t.π_natTransTruncGEOfLE_app a b hab X).trans (Category.comp_id _).symm
  exact isIso_of_hom_comp_eq_id ((t.truncGE b).map ((t.truncGEπ a).app X)) h

end CategoryTheory.Triangulated.TStructure
