/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Univ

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

open Cardinal

variable {C : Type u} [Category.{v} C]

/-- Each hom-set of a category with at most `ℵₙ` arrows has cardinality at most `ℵₙ` (in `v`). -/
theorem mk_hom_le_aleph {n : ℕ}
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n) (X Y : C) :
    #(X ⟶ Y) ≤ Cardinal.aleph.{v} n := by
  have hlift : Cardinal.lift.{max u v} #(X ⟶ Y) ≤
      Cardinal.lift.{max u v} (Cardinal.aleph.{v} n) := by
    rw [Cardinal.lift_aleph, Ordinal.lift_natCast]
    have h := Cardinal.lift_mk_le_lift_mk_of_injective (Arrow.mk_injective X Y)
    rw [Cardinal.lift_id'.{v, max u v}] at h
    exact h.trans hC
  exact Cardinal.lift_le.1 hlift

/-- The `v`-shrunk object type of a category with at most `ℵₙ` arrows has cardinality at most
`ℵₙ`. -/
theorem mk_shrink_obj_le_aleph {n : ℕ} [Small.{v} C]
    (hC : #(Arrow C) ≤ Cardinal.aleph.{max u v} n) :
    #(Shrink.{v} C) ≤ Cardinal.aleph.{v} n := by
  have h : HasCardinalLT (Shrink.{v} C) (Order.succ (Cardinal.aleph.{v} n)) := by
    rw [← hasCardinalLT_iff_of_equiv (equivShrink C)]
    apply hasCardinalLT_of_hasCardinalLT_arrow
    rw [HasCardinalLT, Cardinal.lift_succ, Order.lt_succ_iff, Cardinal.lift_aleph,
      Ordinal.lift_natCast, Cardinal.lift_id'.{v, max u v}]
    exact hC
  rwa [hasCardinalLT_iff_cardinal_mk_lt, Order.lt_succ_iff] at h

end CategoryTheory
