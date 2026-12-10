/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Exactness of `Hom` along distinguished triangles

Let `T : X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle in a pretriangulated category. For every
object `Y`, the sequence `Hom(X₃, Y) ⟶ Hom(X₂, Y) ⟶ Hom(X₁, Y)` of precompositions is exact, and
for every object `X`, the sequence `Hom(X, X₁) ⟶ Hom(X, X₂) ⟶ Hom(X, X₃)` of postcompositions is
exact. These are Mathlib's `CategoryTheory.Pretriangulated.Triangle.yoneda_exact₂` and
`CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂`, stated as `Function.Exact` of additive
maps.

Exactness at the middle term gives a criterion for injectivity: precomposition with `X₁ ⟶ X₂` is
injective on morphisms `X₂ ⟶ B` if and only if every morphism `X₃ ⟶ B` becomes zero when
precomposed with `X₂ ⟶ X₃`, and postcomposition with `X₂ ⟶ X₃` is injective on morphisms
`A ⟶ X₂` if and only if every morphism `A ⟶ X₁` becomes zero when composed with `X₁ ⟶ X₂`. In
particular one vanishing Hom group is enough, and applied to the rotated triangles this gives
injectivity of composition with each of the first two maps of `T`.

## Main results

* `CategoryTheory.Pretriangulated.Triangle.exact_leftComp` and
  `CategoryTheory.Pretriangulated.Triangle.exact_rightComp`: the long exact sequences of `Hom(-, Y)`
  and of `Hom(X, -)` at the middle vertex of a distinguished triangle.
* `CategoryTheory.Pretriangulated.Triangle.mor₁_comp_injective_iff` and
  `CategoryTheory.Pretriangulated.Triangle.comp_mor₂_injective_iff`: the injectivity criteria.
* `CategoryTheory.Pretriangulated.Triangle.mor₁_comp_injective`,
  `CategoryTheory.Pretriangulated.Triangle.mor₂_comp_injective`,
  `CategoryTheory.Pretriangulated.Triangle.comp_mor₂_injective` and
  `CategoryTheory.Pretriangulated.Triangle.comp_mor₁_injective`: injectivity of composition with
  `X₁ ⟶ X₂` or `X₂ ⟶ X₃` when one Hom group vanishes.
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits Preadditive

-- The full name `CategoryTheory.shiftFunctor`: in the `Triangle.` declarations below, a bare
-- `shiftFunctor` would resolve to `Triangle.shiftFunctor`.
variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The long exact sequence of `Hom(-, Y)`** at the middle vertex of a distinguished triangle
`T`: precomposition with `T.mor₂` and then with `T.mor₁` is exact. -/
theorem Triangle.exact_leftComp {T : Triangle C} (hT : T ∈ distTriang C) (Y : C) :
    Function.Exact (leftComp Y T.mor₂) (leftComp Y T.mor₁) := by
  intro g
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ T hT g h
    exact ⟨f, hf.symm⟩
  · rintro ⟨f, rfl⟩
    -- `leftComp Y g f` is `g ≫ f`, by definition of `leftComp`
    exact (comp_distTriang_mor_zero₁₂_assoc T hT f).trans zero_comp

/-- **The long exact sequence of `Hom(X, -)`** at the middle vertex of a distinguished triangle
`T`: postcomposition with `T.mor₁` and then with `T.mor₂` is exact. -/
theorem Triangle.exact_rightComp {T : Triangle C} (hT : T ∈ distTriang C) (X : C) :
    Function.Exact (rightComp X T.mor₁) (rightComp X T.mor₂) := by
  intro g
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ T hT g h
    exact ⟨f, hf.symm⟩
  · rintro ⟨f, rfl⟩
    -- `rightComp X g f` is `f ≫ g`, by definition of `rightComp`
    exact (Category.assoc _ _ _).trans (by rw [comp_distTriang_mor_zero₁₂ T hT, comp_zero])

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, precomposition with `X₁ ⟶ X₂` is
injective on morphisms `X₂ ⟶ B` if and only if every morphism `X₃ ⟶ B` becomes zero when
precomposed with `X₂ ⟶ X₃`. -/
theorem Triangle.mor₁_comp_injective_iff (T : Triangle C) (hT : T ∈ distTriang C) {B : C} :
    (Function.Injective fun g : T.obj₂ ⟶ B ↦ T.mor₁ ≫ g) ↔ ∀ φ : T.obj₃ ⟶ B, T.mor₂ ≫ φ = 0 :=
  -- `AddMonoidHom.toIntLinearMap` has the same underlying function, by definition
  (LinearMap.injective_iff_eq_zero_of_exact (f := (leftComp B T.mor₂).toIntLinearMap)
    (g := (leftComp B T.mor₁).toIntLinearMap) (Triangle.exact_leftComp hT B)).trans
    LinearMap.ext_iff

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, precomposition with `X₁ ⟶ X₂` is
injective on morphisms `X₂ ⟶ B` when `X₃` has no nonzero morphism to `B`. -/
theorem Triangle.mor₁_comp_injective (T : Triangle C) (hT : T ∈ distTriang C) {B : C}
    (h : ∀ φ : T.obj₃ ⟶ B, φ = 0) : Function.Injective fun g : T.obj₂ ⟶ B ↦ T.mor₁ ≫ g :=
  (T.mor₁_comp_injective_iff hT).2 fun φ ↦ by rw [h φ, comp_zero]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, precomposition with `X₂ ⟶ X₃` is
injective on morphisms `X₃ ⟶ B` when `X₁⟦1⟧` has no nonzero morphism to `B`. -/
theorem Triangle.mor₂_comp_injective (T : Triangle C) (hT : T ∈ distTriang C) {B : C}
    (h : ∀ φ : T.obj₁⟦(1 : ℤ)⟧ ⟶ B, φ = 0) :
    Function.Injective fun g : T.obj₃ ⟶ B ↦ T.mor₂ ≫ g :=
  -- by definition of `Triangle.rotate`, `T.rotate` has first map `T.mor₂` and third vertex
  -- `T.obj₁⟦1⟧`
  T.rotate.mor₁_comp_injective (rot_of_distTriang _ hT) h

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, postcomposition with `X₂ ⟶ X₃` is
injective on morphisms `A ⟶ X₂` if and only if every morphism `A ⟶ X₁` becomes zero when composed
with `X₁ ⟶ X₂`. -/
theorem Triangle.comp_mor₂_injective_iff (T : Triangle C) (hT : T ∈ distTriang C) {A : C} :
    (Function.Injective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂) ↔ ∀ φ : A ⟶ T.obj₁, φ ≫ T.mor₁ = 0 :=
  -- `AddMonoidHom.toIntLinearMap` has the same underlying function, by definition
  (LinearMap.injective_iff_eq_zero_of_exact (f := (rightComp A T.mor₁).toIntLinearMap)
    (g := (rightComp A T.mor₂).toIntLinearMap) (Triangle.exact_rightComp hT A)).trans
    LinearMap.ext_iff

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, postcomposition with `X₂ ⟶ X₃` is
injective on morphisms `A ⟶ X₂` when `A` has no nonzero morphism to `X₁`. -/
theorem Triangle.comp_mor₂_injective (T : Triangle C) (hT : T ∈ distTriang C) {A : C}
    (h : ∀ φ : A ⟶ T.obj₁, φ = 0) : Function.Injective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂ :=
  (T.comp_mor₂_injective_iff hT).2 fun φ ↦ by rw [h φ, zero_comp]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`, postcomposition with `X₁ ⟶ X₂` is
injective on morphisms `A ⟶ X₁` when `A` has no nonzero morphism to `X₃⟦-1⟧`. -/
theorem Triangle.comp_mor₁_injective (T : Triangle C) (hT : T ∈ distTriang C) {A : C}
    (h : ∀ φ : A ⟶ T.obj₃⟦(-1 : ℤ)⟧, φ = 0) :
    Function.Injective fun f : A ⟶ T.obj₁ ↦ f ≫ T.mor₁ :=
  -- by definition of `Triangle.invRotate`, `T.invRotate` has first vertex `T.obj₃⟦-1⟧` and
  -- second map `T.mor₁`
  T.invRotate.comp_mor₂_injective (inv_rot_of_distTriang _ hT) h

end CategoryTheory.Pretriangulated
