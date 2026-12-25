/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Order.Partition.Finpartition

import TauCeti.Order.Grade.MaxChain
import TauCeti.Order.Partition.Grade

/-!
# Maximal chains of the partition lattice

Along a maximal chain of partitions of a finite set `s`, from the partition into singletons to the
partition with one part, each step merges two parts into one. So all maximal chains have `#s`
elements when `s` is nonempty, and the partition lattice of `s` determines the number of elements
of `s`.

## Main results

* `IsMaxChain.ncard_eq_card_of_finpartition`: the maximal chains of the partitions of a nonempty
  finite set `s` have `#s` elements.
* `OrderIso.card_eq_of_finpartition`: nonempty finite sets with isomorphic partition lattices have
  the same number of elements.
* `Finpartition.subsingleton_of_card_le_one`: a finite set with at most one element has a single
  partition, so the empty set and a point have isomorphic partition lattices.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
-/

public section

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α} {t : Finset β}

/-- A finite set with at most one element has a single partition. -/
theorem Finpartition.subsingleton_of_card_le_one (hs : #s ≤ 1) : Subsingleton (Finpartition s) :=
  subsingleton_of_forall_eq ⊥ fun P => Finpartition.eq_bot_iff_forall_card_eq_one.2 fun _ hB =>
    ((card_le_card (P.le hB)).trans hs).antisymm (card_pos.2 (P.nonempty_of_mem_parts hB))

/-- Every maximal chain of partitions of a nonempty finite set `s` has `#s` elements. -/
theorem IsMaxChain.ncard_eq_card_of_finpartition (hs : s.Nonempty) {C : Set (Finpartition s)}
    (hC : IsMaxChain (· ≤ ·) C) : C.ncard = #s := by
  rw [hC.ncard_eq_grade_add_one (isGreatest_top_iff.2 hC.top_mem), Finpartition.grade_top,
    Nat.sub_add_cancel hs.card_pos]

/-- Two nonempty finite sets with isomorphic partition lattices have the same number of elements. -/
theorem OrderIso.card_eq_of_finpartition (hs : s.Nonempty) (ht : t.Nonempty)
    (e : Finpartition s ≃o Finpartition t) : #s = #t := by
  obtain ⟨C, hC, -⟩ := (IsChain.empty (α := Finpartition s) (r := (· ≤ ·))).exists_maxChain
  rw [← hC.ncard_eq_card_of_finpartition hs, ← (hC.image e).ncard_eq_card_of_finpartition ht,
    Set.ncard_image_of_injective _ e.injective]
