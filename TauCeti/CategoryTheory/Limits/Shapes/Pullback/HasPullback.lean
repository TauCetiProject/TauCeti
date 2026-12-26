/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks along a first projection

`CategoryTheory.Limits.hasPullback_fst_of_comp` gives the iterated pullback needed to
restrict a base change to a map into the original source. It generalizes the instance in
`Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic` by replacing
`HasPullbacksAlong g` with the existence of the two relevant pullbacks along `g`.
-/

public section

namespace CategoryTheory.Limits

/-- If `f` and `e ≫ f` have pullbacks along `g`, then `e` has a pullback along the first
projection of `pullback f g`. -/
theorem hasPullback_fst_of_comp {C : Type*} [Category* C] {W X Y Z : C}
    (e : W ⟶ X) (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] [HasPullback (e ≫ f) g] :
    HasPullback e (pullback.fst f g) :=
  ((IsPullback.of_hasPullback (e ≫ f) g).of_bot' (.of_hasPullback f g)).hasPullback

end CategoryTheory.Limits
