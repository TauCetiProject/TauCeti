/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple

/-!
# Restriction of the comparison of the outer adjoints

The middle functor sends the comparison to the identity after the unit and counit
identify both ends with the original object.
-/

public section

namespace CategoryTheory.Adjunction.Triple

variable {C D : Type*} [Category* C] [Category* D]
  {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D} (t : Triple F G H)
  [F.Full] [F.Faithful]

/-- The comparison restricts to the identity under the two adjunctions. -/
@[reassoc (attr := simp)]
lemma adj₁_unit_app_map_leftToRight_app_adj₂_counit_app (X : C) :
    t.adj₁.unit.app X ≫ G.map (t.leftToRight.app X) ≫ t.adj₂.counit.app X = 𝟙 X := by
  let η : X ⟶ G.obj (F.obj X) := t.adj₁.unit.app X
  have : IsIso η := inferInstanceAs (IsIso (t.adj₁.unit.app X))
  have hε : G.map (H.map η) ≫ t.adj₂.counit.app (G.obj (F.obj X)) =
      t.adj₂.counit.app X ≫ η := t.adj₂.counit_naturality η
  have hη : t.leftToRight.app X ≫ H.map η = t.adj₂.unit.app (F.obj X) :=
    t.leftToRight_app_map_adj₁_unit_app X
  -- The unit starts and the counit ends at (𝟭 C).obj X. Write this object as X and
  -- (H ⋙ G).obj X as G.obj (H.obj X) so that cancellation by η and the rewrite
  -- with hε use the same component types.
  change η ≫ G.map (t.leftToRight.app X) ≫ (t.adj₂.counit.app X : G.obj (H.obj X) ⟶ X) = 𝟙 X
  rw [← cancel_mono η, Category.id_comp, Category.assoc, Category.assoc, ← hε,
    ← G.map_comp_assoc, hη, t.adj₂.left_triangle_components, Category.comp_id]

end CategoryTheory.Adjunction.Triple
