/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Points of a base change

Let `g : Y ⟶ X` be a morphism of a category, `A` an object over `X` and `B` an object over `Y`, with
a morphism `q : B ⟶ A` over `g`. If the resulting square is cartesian, then for every object `T`
over `Y` the morphisms `T ⟶ B` over `Y` correspond to the morphisms `T ⟶ A` over `X`. No pullback
functor is chosen; for the chosen pullbacks of Mathlib this is the adjunction between `Over.map g`
and `Over.pullback g`.

## Main declarations

* `CategoryTheory.Over.bijective_map_comp_of_isPullback`.
-/

public section

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {X Y : C} {g : Y ⟶ X} {B : Over Y} {A : Over X}

/-- If the square given by a morphism `q` from `B` over `Y` to `A` over `X` is cartesian, then the
points of `B` over `T : Over Y` are the points of `A` over `T`, regarded as an object over `X`. -/
lemma bijective_map_comp_of_isPullback (q : (Over.map g).obj B ⟶ A)
    (h : IsPullback q.left B.hom A.hom g) (T : Over Y) :
    Function.Bijective fun t : T ⟶ B ↦ (Over.map g).map t ≫ q := by
  refine ⟨fun t t' ht ↦ ?_, fun s ↦ ?_⟩
  · ext
    refine h.hom_ext ?_ ((Over.w t).trans (Over.w t').symm)
    simpa using congrArg CommaMorphism.left ht
  · refine ⟨Over.homMk (h.lift s.left T.hom (Over.w s)) (h.lift_snd _ _ _), ?_⟩
    ext
    simp

end CategoryTheory.Over
