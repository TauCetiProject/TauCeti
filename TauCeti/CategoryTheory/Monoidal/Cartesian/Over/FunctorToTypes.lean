/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Products over a functor to types, elementwise

For functors to types `Z` and `W` over `A`, the product `Z ⊗ W` in `Over A` is the fibre product
`Z ×_A W`. This file describes it on elements: a morphism over `A` preserves the images of elements
in `A` (`CategoryTheory.Over.hom_app_left_app`), and two elements of `Z` and `W` with the same image
in `A` are the projections of an element of `Z ⊗ W`
(`CategoryTheory.Over.exists_fst_left_app_eq_and_snd_left_app_eq`).

In any category with pullbacks, the two projections of `Z ⊗ W` are jointly monic
(`CategoryTheory.Over.jointlyMono₂_fst_left_snd_left`).
-/

public section

universe w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.Over

attribute [local instance] Over.cartesianMonoidalCategory

/-- The projections of a product `Z ⊗ W` over `A` are jointly monic: it is a subobject of the
product of the underlying objects, if that exists. -/
instance jointlyMono₂_fst_left_snd_left {C : Type*} [Category* C] [HasPullbacks C] {A : C}
    (Z W : Over A) : JointlyMono₂ (fst Z W).left (snd Z W).left where
  right_cancellation _ f g h₁ h₂ := by
    rw [fst_left] at h₁
    rw [snd_left] at h₂
    exact pullback.hom_ext h₁ h₂

variable {J : Type*} [Category* J] {A : J ⥤ Type w} {Z W : Over A} {j : J}

/-- A morphism over `A` preserves the image of an element in `A`. -/
@[simp]
lemma hom_app_left_app (k : Z ⟶ W) (z : Z.left.obj j) :
    W.hom.app j (k.left.app j z) = Z.hom.app j z :=
  congr($(Over.w k).app j z)

/-- Two elements of functors over `A` with the same image in `A` are the projections of an element
of the product over `A`. -/
lemma exists_fst_left_app_eq_and_snd_left_app_eq (z : Z.left.obj j) (w : W.left.obj j)
    (h : Z.hom.app j z = W.hom.app j w) : ∃ y : (Z ⊗ W).left.obj j,
      (fst Z W).left.app j y = z ∧ (snd Z W).left.app j y = w := by
  rw [fst_left, snd_left]
  -- `(Z ⊗ W).left` is `pullback Z.hom W.hom`, by definition (`Over.tensorObj_left`)
  exact ⟨FunctorToTypes.pullbackMk z w h, FunctorToTypes.fst_app_pullbackMk z w h,
    FunctorToTypes.snd_app_pullbackMk z w h⟩

end CategoryTheory.Over
