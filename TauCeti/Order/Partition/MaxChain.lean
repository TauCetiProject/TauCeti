/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Order.Partition.Finpartition

import TauCeti.Order.Grade
import TauCeti.Order.Grade.MaxChain
import TauCeti.Order.Partition.Coarsen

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

/-- A partition covering `P` has one part fewer than `P`: it merges two parts of `P`. -/
private theorem CovBy.card_parts_add_one {P Q : Finpartition s} (h : P ⋖ Q) :
    #Q.parts + 1 = #P.parts := by
  obtain ⟨R, rfl⟩ := Finpartition.exists_coarsen_eq_iff.2 h.le
  have hR : R ≠ ⊥ := fun hR => h.ne (by rw [hR, Finpartition.coarsen_bot])
  -- `R` puts two different parts `c`, `d` of `P` together
  obtain ⟨u, hu, hu1⟩ : ∃ u ∈ R.parts, #u ≠ 1 := by
    simpa [Finpartition.eq_bot_iff_forall_card_eq_one] using hR
  have hu0 : 0 < #u := card_pos.2 (R.nonempty_of_mem_parts hu)
  obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.1 (show 1 < #u by omega)
  have hsub : {c, d} ⊆ P.parts := insert_subset (R.le hu hc) (singleton_subset_iff.2 (R.le hu hd))
  -- as nothing lies strictly between `P` and its coarsening, `R` merges exactly these two
  have hle : Finpartition.pairPartition P.parts c d hsub ≤ R :=
    Finpartition.pairPartition_le_iff.2 (by rwa [R.part_eq_of_mem hu hc])
  have hne : Finpartition.pairPartition P.parts c d hsub ≠ ⊥ :=
    Finpartition.pairPartition_eq_bot_iff.not.2 hcd
  have heq : Finpartition.pairPartition P.parts c d hsub = R :=
    P.coarsen_injective <|
      (h.eq_or_eq (P.le_coarsen _) (Finpartition.coarsen_mono hle)).resolve_left
        fun he => hne (P.coarsen_injective (he.trans P.coarsen_bot.symm))
  have hparts : R.parts = insert {c, d} ((P.parts \ {c, d}).map ⟨_, singleton_injective⟩) := by
    ext B
    simp only [← heq, Finpartition.mem_parts_pairPartition, mem_insert, mem_map,
      Function.Embedding.coeFn_mk]
  have hnot : {c, d} ∉ (P.parts \ {c, d}).map ⟨_, singleton_injective⟩ := fun hmem => by
    obtain ⟨x, -, hx⟩ := mem_map.1 hmem
    simpa [card_pair hcd] using congrArg card hx
  have := card_le_card hsub
  rw [card_pair hcd] at this
  rw [Finpartition.card_parts_coarsen, hparts, card_insert_of_notMem hnot, card_map,
    card_sdiff_of_subset hsub, card_pair hcd]
  omega

/-- Every maximal chain of partitions of a nonempty finite set `s` has `#s` elements. -/
theorem IsMaxChain.ncard_eq_card_of_finpartition (hs : s.Nonempty) {C : Set (Finpartition s)}
    (hC : IsMaxChain (· ≤ ·) C) : C.ncard = #s := by
  let _ : GradeMinOrder ℕ (Finpartition s) := .ofCovBy (fun P => #s - #P.parts)
    (fun P hP => by rw [isMin_iff_eq_bot.1 hP, Finpartition.card_bot, Nat.sub_self])
    fun P Q h => by
      have := h.card_parts_add_one
      have := P.card_parts_le_card
      omega
  have hgrade : grade ℕ (⊤ : Finpartition s) = #s - #(⊤ : Finpartition s).parts :=
    GradeMinOrder.grade_ofCovBy _ _ _ _
  rw [hC.ncard_eq_grade_add_one (isGreatest_top_iff.2 hC.top_mem), hgrade,
    Finpartition.parts_top hs.ne_empty, card_singleton, Nat.sub_add_cancel hs.card_pos]

/-- Two nonempty finite sets with isomorphic partition lattices have the same number of elements. -/
theorem OrderIso.card_eq_of_finpartition (hs : s.Nonempty) (ht : t.Nonempty)
    (e : Finpartition s ≃o Finpartition t) : #s = #t := by
  obtain ⟨C, hC, -⟩ := (IsChain.empty (α := Finpartition s) (r := (· ≤ ·))).exists_maxChain
  rw [← hC.ncard_eq_card_of_finpartition hs, ← (hC.image e).ncard_eq_card_of_finpartition ht,
    Set.ncard_image_of_injective _ e.injective]
