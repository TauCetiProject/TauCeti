/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Naturality of the adjunction hom equivalence

Equality after postcomposition can be checked on adjoint transposes by
`CategoryTheory.Adjunction.homEquiv_comp_map_eq_iff`.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

/-- Postcomposing two adjoint transposes with `G.map a` gives equal morphisms exactly when
postcomposing the original morphisms with `a` gives equal morphisms. -/
theorem homEquiv_comp_map_eq_iff (adj : F ⊣ G) {X : C} {Y Y' : D}
    (u v : F.obj X ⟶ Y) (a : Y ⟶ Y') :
    adj.homEquiv X Y u ≫ G.map a = adj.homEquiv X Y v ≫ G.map a ↔ u ≫ a = v ≫ a := by
  rw [← adj.homEquiv_naturality_right u a, ← adj.homEquiv_naturality_right v a]
  exact (adj.homEquiv X Y').injective.eq_iff

end CategoryTheory.Adjunction
