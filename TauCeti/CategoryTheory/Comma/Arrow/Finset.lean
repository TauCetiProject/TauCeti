/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Arrow.Small
public import TauCeti.Logic.Small.Finset

/-!
# Smallness of arrows between finite subsets

The total arrow type of the inclusion category on `Finset I` and that of its opposite
are small in a given universe exactly when `I` is small in that universe. The reverse
inclusion case supplies the universe condition for products indexed by finite subsets
in the proof of Proposition 11.24 of Scholze's *Étale cohomology of diamonds*.

The inclusion category is thin and hence locally small in every universe. We combine
the locally small criterion with the size criterion for finite subsets.
The opposite case uses `Arrow.opEquiv`.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 11.24.
* Mathlib, `CategoryTheory.small_of_small_arrow` and `CategoryTheory.Arrow.opEquiv`.
-/

public section

universe w u

namespace CategoryTheory

/-- The total arrow type of the inclusion category on finite subsets is small exactly
when the indexing type is small. -/
@[simp] theorem small_arrow_finset_iff (I : Type u) :
    Small.{w} (Arrow (Finset I)) ↔ Small.{w} I :=
  (small_arrow_iff_of_locallySmall (Finset I)).trans (TauCeti.small_finset_iff I)

/-- The total arrow type of the reverse-inclusion category on finite subsets is small
exactly when the indexing type is small. In particular, the same criterion applies in
universe zero even when `I` belongs to a higher universe. -/
@[simp] theorem small_finset_arrow_iff (I : Type u) :
    Small.{w} (Arrow (Finset I)ᵒᵖ) ↔ Small.{w} I :=
  (small_congr (Arrow.opEquiv (Finset I))).trans (small_arrow_finset_iff I)

example : Unique (Arrow (Finset Empty)ᵒᵖ) := by
  let X := Opposite.op (∅ : Finset Empty)
  refine ⟨⟨Arrow.mk (𝟙 X)⟩, fun f => ?_⟩
  exact Arrow.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

example : Small.{0} (Arrow (Finset Empty)ᵒᵖ) :=
  (small_finset_arrow_iff Empty).mpr inferInstance

example : Small.{0} (Arrow (Finset ℕ)ᵒᵖ) :=
  (small_finset_arrow_iff ℕ).mpr inferInstance

example : ¬ Small.{0} (Arrow (Finset Type)ᵒᵖ) :=
  fun h => not_small_type ((small_finset_arrow_iff Type).mp h)

end CategoryTheory
