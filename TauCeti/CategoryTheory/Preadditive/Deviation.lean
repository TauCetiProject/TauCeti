/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The deviation of a functor from additivity

A functor `F : C ⥤ D` between preadditive categories, not assumed additive, has a *deviation*
`F(f + g) - F(f) - F(g)` at each pair of parallel morphisms `f` and `g`
(`CategoryTheory.Functor.deviation`). It vanishes for all pairs exactly when `F` is additive
(`CategoryTheory.Functor.additive_iff_deviation_eq_zero`), and it is natural: composing both
morphisms with a third one composes the deviation with its image under `F`.

## References

* S. Eilenberg and S. Mac Lane, *On the groups `H(Π, n)`, II*, Ann. of Math. 60 (1954), 49–139.
-/

public section

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D]
  [Preadditive E] (F : C ⥤ D)

/-- The deviation `F(f + g) - F(f) - F(g)` of a functor `F` from additivity at `f` and `g`. -/
def deviation {A B : C} (f g : A ⟶ B) : F.obj A ⟶ F.obj B :=
  F.map (f + g) - F.map f - F.map g

theorem deviation_def {A B : C} (f g : A ⟶ B) :
    F.deviation f g = F.map (f + g) - F.map f - F.map g :=
  (rfl)

theorem deviation_comm {A B : C} (f g : A ⟶ B) : F.deviation f g = F.deviation g f := by
  rw [deviation_def, deviation_def, add_comm f g, sub_right_comm]

/-- The deviation of an additive functor is zero. -/
@[simp]
theorem deviation_eq_zero [F.Additive] {A B : C} (f g : A ⟶ B) : F.deviation f g = 0 := by
  rw [deviation_def, F.map_add, add_sub_cancel_left, sub_self]

/-- A functor is additive exactly when all its deviations vanish. -/
theorem additive_iff_deviation_eq_zero :
    F.Additive ↔ ∀ ⦃A B : C⦄ (f g : A ⟶ B), F.deviation f g = 0 :=
  ⟨fun _ _ _ ↦ F.deviation_eq_zero, fun h ↦ ⟨fun {_ _ f g} ↦ by
    rw [← sub_eq_zero, ← sub_sub, ← deviation_def, h]⟩⟩

/-- Precomposing both morphisms with `k` precomposes the deviation with `F.map k`. -/
@[reassoc]
theorem map_comp_deviation {A A' B : C} (k : A' ⟶ A) (f g : A ⟶ B) :
    F.map k ≫ F.deviation f g = F.deviation (k ≫ f) (k ≫ g) := by
  simp only [deviation_def, Preadditive.comp_sub, ← F.map_comp, Preadditive.comp_add]

/-- Postcomposing both morphisms with `k` postcomposes the deviation with `F.map k`. -/
@[reassoc]
theorem deviation_comp_map {A B B' : C} (f g : A ⟶ B) (k : B ⟶ B') :
    F.deviation f g ≫ F.map k = F.deviation (f ≫ k) (g ≫ k) := by
  simp only [deviation_def, Preadditive.sub_comp, ← F.map_comp, Preadditive.add_comp]

variable {F} in
/-- The deviation is natural in the functor. -/
@[reassoc]
theorem deviation_comp_app {F' : C ⥤ D} (α : F ⟶ F') {A B : C} (f g : A ⟶ B) :
    F.deviation f g ≫ α.app B = α.app A ≫ F'.deviation f g := by
  simp only [deviation_def, Preadditive.sub_comp, Preadditive.comp_sub, α.naturality]

/-- An additive functor `G` sends the deviation of `F` to that of `F ⋙ G`. -/
theorem map_deviation (G : D ⥤ E) [G.Additive] {A B : C} (f g : A ⟶ B) :
    G.map (F.deviation f g) = (F ⋙ G).deviation f g := by
  simp only [deviation_def, G.map_sub, comp_map]

/-- Precomposing `F` with an additive functor `H` evaluates the deviation at the images under
`H`. -/
theorem deviation_comp (H : E ⥤ C) [H.Additive] {A B : E} (f g : A ⟶ B) :
    (H ⋙ F).deviation f g = F.deviation (H.map f) (H.map g) := by
  simp only [deviation_def, H.map_add, comp_map, comp_obj]

/-- The deviation of postcomposition with `F` on functor categories is computed objectwise. -/
@[simp]
theorem whiskeringRight_obj_deviation_app {K : Type*} [Category* K] {P Q : K ⥤ C} (f g : P ⟶ Q)
    (S : K) :
    (((whiskeringRight K C D).obj F).deviation f g).app S = F.deviation (f.app S) (g.app S) := by
  simp [deviation_def]

end CategoryTheory.Functor
