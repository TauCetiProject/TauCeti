/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Small models from small total arrow types

If the total arrow type of a category is small in universe `w`, then the category is
essentially small in that universe (`CategoryTheory.essentiallySmall_of_small_arrow`).
This lets one use the same `SmallModel` for diagrams in different target categories.

## References

* P. Scholze, *Étale cohomology of diamonds* (2017), Proposition 6.5 and the proofs of
  Lemmas 11.22 and 12.17, for the use of cofiltered limits of affinoid perfectoid spaces.
* Mathlib's `small_of_small_arrow` and `locallySmall_of_small_arrow` give the two
  size bounds used here.
-/

public section

universe w v u

namespace CategoryTheory

/-- Smallness of the total arrow type in universe `w` gives a small model in that universe. -/
theorem essentiallySmall_of_small_arrow (J : Type u) [Category.{v} J] [Small.{w} (Arrow J)] :
    EssentiallySmall.{w} J := by
  let _ := small_of_small_arrow.{w} J
  let _ := locallySmall_of_small_arrow.{w} J
  infer_instance

end CategoryTheory
