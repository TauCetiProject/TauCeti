/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Projections of preserved binary products

The image of a binary product presentation respects the projections of an isomorphic
product in the target category.
-/

public section

namespace CategoryTheory.Limits.PreservesLimitPair

/-- The comparison of two binary product presentations intertwines their projections when
the functor's product comparison intertwines the chosen projections. -/
theorem mapIso_hom_comp_projection {C D : Type*} [Category* C] [Category* D]
    {A B X Y : C} [HasBinaryProduct X Y] (F : C ⥤ D)
    [HasBinaryProduct (F.obj X) (F.obj Y)] [PreservesLimit (pair X Y) F]
    (e : A ≅ X ⨯ Y) {W : D} (comparison : F.obj X ⨯ F.obj Y ≅ W)
    {p : X ⨯ Y ⟶ B} {q : F.obj X ⨯ F.obj Y ⟶ F.obj B} {r : W ⟶ F.obj B}
    (hproj : comparison.hom ≫ r = q) (hpres : (iso F X Y).hom ≫ q = F.map p) :
    (F.mapIso e ≪≫ iso F X Y ≪≫ comparison).hom ≫ r = F.map (e.hom ≫ p) := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, hproj, hpres, Functor.map_comp]

end CategoryTheory.Limits.PreservesLimitPair
