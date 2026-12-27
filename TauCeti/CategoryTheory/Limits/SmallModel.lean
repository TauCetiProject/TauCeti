/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Reindexing cofiltered limits in a smaller universe

For a cofiltered category with small total arrow type,
`CategoryTheory.IsCofiltered.exists_small_cofiltered_reindex` gives a small cofiltered
index for computing limits. Restriction along its equivalence preserves and reflects
the universal property of a cone. For a diagram with a limit, the comparison is
the canonical map from the original limit to the restricted limit.

## References

* P. Scholze, *Étale cohomology of diamonds* (2017), Proposition 6.5 and the proofs of
  Lemmas 11.22 and 12.17, for the use of cofiltered limits of affinoid perfectoid spaces.
* Mathlib's `small_of_small_arrow`, `locallySmall_of_small_arrow`, `equivSmallModel`,
  `IsCofiltered.of_equivalence` and `Functor.Initial.isLimitWhiskerEquiv` supply
  the categorical reduction.
-/

public section

universe w v u v' u'

namespace CategoryTheory.IsCofiltered

open Limits

/-- If the arrows of a cofiltered category `J` form a small type in universe `w`, there
is a cofiltered category `K` in that universe and an equivalence `e : K ≌ J`. For every
diagram `F` in `C`, a cone is limiting exactly when its restriction along `e.functor` is.
If `F` has a limit, the canonical comparison `limit.pre F e.functor` is an isomorphism. -/
theorem exists_small_cofiltered_reindex (J : Type u) [Category.{v} J] [IsCofiltered J]
    [Small.{w} (Arrow J)] (C : Type u') [Category.{v'} C] :
    ∃ (K : Type w) (_ : SmallCategory K) (_ : IsCofiltered K) (e : K ≌ J),
      ∀ F : J ⥤ C,
        (∀ t : Cone F, Nonempty (IsLimit (t.whisker e.functor)) ↔ Nonempty (IsLimit t)) ∧
        ∀ [HasLimit F], IsIso (limit.pre F e.functor) := by
  let _ := small_of_small_arrow.{w} J
  let _ := locallySmall_of_small_arrow.{w} J
  let e := equivSmallModel.{w} J
  refine ⟨_, _, of_equivalence e, e.symm, fun F ↦ ⟨fun t ↦ ?_, inferInstance⟩⟩
  exact (Functor.Initial.isLimitWhiskerEquiv e.inverse t).nonempty_congr

end CategoryTheory.IsCofiltered
