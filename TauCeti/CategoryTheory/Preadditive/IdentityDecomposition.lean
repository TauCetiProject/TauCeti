/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Extensionality from a decomposition of the identity

Let `∑ k, p k ≫ q k = 𝟙 X` be a finite decomposition of the identity of an object `X` of a
preadditive category. An additive functor `F` preserves it, so the morphisms `F.map (q k)` are
jointly epimorphic: a morphism out of `F.obj X` is determined by its composites with them
(`CategoryTheory.Functor.hom_ext_of_sum_comp_eq_id`). No biproduct is needed, and the
`q k ≫ p k` need not be identities. Dually, the morphisms `F.map (p k)` are jointly monomorphic
(`CategoryTheory.Functor.hom_ext_of_sum_comp_eq_id'`).
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]

/-- If `∑ k, p k ≫ q k = 𝟙 X`, morphisms out of `F.obj X`, for an additive functor `F`, are
determined by their composites with the morphisms `F.map (q k)`. -/
theorem hom_ext_of_sum_comp_eq_id (F : C ⥤ D) [F.Additive] {X : C} {K : Type*} [Fintype K]
    {Y : K → C} {p : ∀ k, X ⟶ Y k} {q : ∀ k, Y k ⟶ X} (hpq : ∑ k, p k ≫ q k = 𝟙 X) {Z : D}
    {f g : F.obj X ⟶ Z} (h : ∀ k, F.map (q k) ≫ f = F.map (q k) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← hpq, F.map_sum]
  simp only [Preadditive.sum_comp, F.map_comp, Category.assoc, h]

/-- If `∑ k, p k ≫ q k = 𝟙 X`, morphisms into `F.obj X`, for an additive functor `F`, are
determined by their composites with the morphisms `F.map (p k)`. -/
theorem hom_ext_of_sum_comp_eq_id' (F : C ⥤ D) [F.Additive] {X : C} {K : Type*} [Fintype K]
    {Y : K → C} {p : ∀ k, X ⟶ Y k} {q : ∀ k, Y k ⟶ X} (hpq : ∑ k, p k ≫ q k = 𝟙 X) {Z : D}
    {f g : Z ⟶ F.obj X} (h : ∀ k, f ≫ F.map (p k) = g ≫ F.map (p k)) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← F.map_id, ← hpq, F.map_sum]
  simp only [Preadditive.comp_sum, F.map_comp, reassoc_of% h]

end CategoryTheory.Functor
