/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Lattice
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Covers of finite partitions

Merging two parts `b` and `c` of a finite partition `P` of an element `a` of a modular lattice gives
the partition `P.mergeParts` in which `b` and `c` are replaced by `b ⊔ c`. It is the finest
partition that `P` refines and that has a part above both `b` and `c`, and it has one part fewer
than `P` when `b ≠ c`. These are all the covers in the refinement order: `P ⋖ Q` exactly when `Q`
arises from `P` by merging two distinct parts, and exactly when `P` refines `Q` and `Q` has one part
fewer. So the number of parts drops by one along every cover, which is why partitions of a finite
set are graded by the number of its points minus the number of parts.

## Main declarations

* `Finpartition.card_parts_strictAnti`: a strictly coarser partition has strictly fewer parts.
* `Finpartition.mergeParts`: the partition obtained by merging two parts.
* `Finpartition.mergeParts_le_iff`: which partitions it refines.
* `Finpartition.mem_part_mergeParts_iff`: which points of a finite set share a part after merging.
* `Finpartition.mergeParts_sup_eq_mergeParts`: the join of `Q` with a partition obtained by merging
  two parts of a refinement of `Q`.
* `Finpartition.covBy_iff`: the covers of `P` are obtained by merging two distinct parts of `P`.
* `Finpartition.covBy_iff_le_and_card`: they are the coarser partitions with one part fewer.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
-/

public section

open Finset

namespace Finpartition

section StrictRefinement

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {a : α}

/-- A strictly coarser finite partition has strictly fewer parts. -/
theorem card_parts_strictAnti : StrictAnti fun P : Finpartition a => #P.parts :=
  fun _ _ h => lt_of_not_ge fun hc => h.ne (eq_of_le_of_card_parts_le h.le hc)

/-- If `P` strictly refines `Q`, some part of `Q` lies above two distinct parts of `P`. -/
theorem exists_ne_le_of_lt {P Q : Finpartition a} (h : P < Q) :
    ∃ b ∈ P.parts, ∃ c ∈ P.parts, b ≠ c ∧ ∃ d ∈ Q.parts, b ≤ d ∧ c ≤ d := by
  obtain ⟨b, c, hne, hbc⟩ := Fintype.exists_ne_map_eq_of_card_lt (refinementParent h.le)
    (by simpa using card_parts_strictAnti h)
  exact ⟨b, b.property, c, c.property, Subtype.coe_ne_coe.2 hne, _,
    (refinementParent h.le b).property, le_refinementParent _ _, hbc ▸ le_refinementParent _ _⟩

end StrictRefinement

variable {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α] {a b c : α}
  {P Q : Finpartition a}

/-- The finite partition obtained from `P` by merging its parts `b` and `c` into `b ⊔ c`. -/
def mergeParts (P : Finpartition a) (hb : b ∈ P.parts) (hc : c ∈ P.parts) : Finpartition a :=
  (P.ofSubset (parts := (P.parts.erase b).erase c)
    ((erase_subset _ _).trans (erase_subset _ _)) rfl).extend (b := b ⊔ c)
    (ne_bot_of_le_ne_bot (P.ne_bot hb) le_sup_left)
    (by
      have h := P.supIndep.disjoint_sup_sup (u := (P.parts.erase b).erase c) (v := {b, c})
        ((erase_subset _ _).trans (erase_subset _ _)) (by grind) (by grind [disjoint_left])
      simpa using h)
    (by
      have h : (P.parts.erase b).erase c ∪ {b, c} = P.parts := by grind
      have hsup := congrArg (Finset.sup · id) h
      simp only [sup_union, sup_insert, sup_singleton, id, P.sup_parts] at hsup
      exact hsup)

/-- The parts of the partition obtained by merging `b` and `c` are `b ⊔ c` and the parts of `P`
other than `b` and `c`. -/
@[simp]
theorem parts_mergeParts (hb : b ∈ P.parts) (hc : c ∈ P.parts) :
    (P.mergeParts hb hc).parts = insert (b ⊔ c) ((P.parts.erase b).erase c) :=
  (rfl)

/-- Merging the parts `b` and `c` of `P` gives a refinement of `Q` exactly when `P` refines `Q` and
`Q` has a part above both `b` and `c`. -/
theorem mergeParts_le_iff (hb : b ∈ P.parts) (hc : c ∈ P.parts) :
    P.mergeParts hb hc ≤ Q ↔ P ≤ Q ∧ ∃ d ∈ Q.parts, b ≤ d ∧ c ≤ d := by
  simp only [le_def, parts_mergeParts, forall_mem_insert, sup_le_iff, mem_erase]
  refine ⟨fun ⟨⟨d, hd, hbd, hcd⟩, h⟩ => ⟨fun e he => ?_, d, hd, hbd, hcd⟩,
    fun ⟨h, hd⟩ => ⟨hd, fun e he => h e he.2.2⟩⟩
  by_cases heb : e = b
  · exact ⟨d, hd, heb ▸ hbd⟩
  by_cases hec : e = c
  · exact ⟨d, hd, hec ▸ hcd⟩
  exact h e ⟨hec, heb, he⟩

/-- A finite partition refines the partition obtained by merging two of its parts. -/
theorem le_mergeParts (hb : b ∈ P.parts) (hc : c ∈ P.parts) : P ≤ P.mergeParts hb hc :=
  ((mergeParts_le_iff hb hc).1 le_rfl).1

/-- Merging two distinct parts lowers the number of parts by one. -/
theorem card_parts_mergeParts_add_one (hb : b ∈ P.parts) (hc : c ∈ P.parts) (hbc : b ≠ c) :
    #(P.mergeParts hb hc).parts + 1 = #P.parts := by
  rw [mergeParts, card_extend, ofSubset_parts, card_erase_add_one (mem_erase.2 ⟨hbc.symm, hc⟩),
    card_erase_add_one hb]

/-- Every cover of `P` in the refinement order merges two distinct parts of `P`. -/
private theorem exists_mergeParts_eq_of_covBy (h : P ⋖ Q) :
    ∃ b, ∃ hb : b ∈ P.parts, ∃ c, ∃ hc : c ∈ P.parts, b ≠ c ∧ P.mergeParts hb hc = Q := by
  obtain ⟨b, hb, c, hc, hbc, hd⟩ := exists_ne_le_of_lt h.lt
  refine ⟨b, hb, c, hc, hbc, (h.eq_or_eq (le_mergeParts hb hc)
    ((mergeParts_le_iff hb hc).2 ⟨h.le, hd⟩)).resolve_left fun heq => ?_⟩
  have hcard := card_parts_mergeParts_add_one hb hc hbc
  rw [heq] at hcard
  omega

omit [DecidableEq α] in
/-- A finite partition covers `P` in the refinement order exactly when `P` refines it and it has one
part fewer than `P`. -/
theorem covBy_iff_le_and_card : P ⋖ Q ↔ P ≤ Q ∧ #Q.parts + 1 = #P.parts := by
  classical
  refine ⟨fun h => ⟨h.le, ?_⟩, fun ⟨hle, hcard⟩ => ⟨hle.lt_of_ne ?_, fun R hPR hRQ => ?_⟩⟩
  · obtain ⟨b, hb, c, hc, hbc, rfl⟩ := exists_mergeParts_eq_of_covBy h
    exact card_parts_mergeParts_add_one hb hc hbc
  · rintro rfl
    omega
  · have := card_parts_strictAnti hPR
    have := card_parts_strictAnti hRQ
    dsimp only at *
    omega

/-- Merging two distinct parts of a finite partition gives a cover of it. -/
theorem covBy_mergeParts (hb : b ∈ P.parts) (hc : c ∈ P.parts) (hbc : b ≠ c) :
    P ⋖ P.mergeParts hb hc :=
  covBy_iff_le_and_card.2 ⟨le_mergeParts hb hc, card_parts_mergeParts_add_one hb hc hbc⟩

/-- **Covers of finite partitions.** A finite partition `Q` covers `P` in the refinement order
exactly when `Q` is obtained from `P` by merging two distinct parts `b` and `c` into `b ⊔ c`. -/
theorem covBy_iff : P ⋖ Q ↔ ∃ b ∈ P.parts, ∃ c ∈ P.parts, b ≠ c ∧
    Q.parts = insert (b ⊔ c) ((P.parts.erase b).erase c) := by
  refine ⟨fun h => ?_, fun ⟨b, hb, c, hc, hbc, hQ⟩ => ?_⟩
  · obtain ⟨b, hb, c, hc, hbc, rfl⟩ := exists_mergeParts_eq_of_covBy h
    exact ⟨b, hb, c, hc, hbc, parts_mergeParts hb hc⟩
  · obtain rfl : P.mergeParts hb hc = Q := Finpartition.ext (hQ ▸ parts_mergeParts hb hc)
    exact covBy_mergeParts hb hc hbc

section Finset

variable {α : Type*} [DecidableEq α] {s b c d e : Finset α} {P Q : Finpartition s} {x y : α}

/-- After merging the parts `b` and `c` of a partition of a finite set, the part through a point of
`b ∪ c` is `b ∪ c`. -/
@[simp]
theorem part_mergeParts_of_mem (hb : b ∈ P.parts) (hc : c ∈ P.parts) (hx : x ∈ b ∪ c) :
    (P.mergeParts hb hc).part x = b ∪ c :=
  part_eq_of_mem _ (by simp) hx

/-- After merging the parts `b` and `c` of a partition `P` of a finite set, two points lie in a
common part exactly when they do so in `P` or both lie in `b ∪ c`. -/
@[simp]
theorem mem_part_mergeParts_iff (hb : b ∈ P.parts) (hc : c ∈ P.parts) :
    y ∈ (P.mergeParts hb hc).part x ↔ y ∈ P.part x ∨ x ∈ b ∪ c ∧ y ∈ b ∪ c := by
  simp only [mem_part_iff_exists, parts_mergeParts]
  grind

/-- Merging the parts `b` and `c` of a partition of a finite set does not change the part through a
point outside `b ∪ c`. -/
@[simp]
theorem part_mergeParts_of_notMem (hb : b ∈ P.parts) (hc : c ∈ P.parts) (hx : x ∉ b ∪ c) :
    (P.mergeParts hb hc).part x = P.part x := by
  ext y
  simp [hx]

/-- Let `P` refine `Q`, and let `d` and `e` be the parts of `Q` containing the parts `b` and `c` of
`P`. The join of `Q` with the partition obtained from `P` by merging `b` and `c` is obtained from
`Q` by merging `d` and `e`. The parts `d` and `e` may be equal, and then the join is `Q`. -/
theorem mergeParts_sup_eq_mergeParts (hPQ : P ≤ Q) (hb : b ∈ P.parts) (hc : c ∈ P.parts)
    (hd : d ∈ Q.parts) (he : e ∈ Q.parts) (hbd : b ⊆ d) (hce : c ⊆ e) :
    P.mergeParts hb hc ⊔ Q = Q.mergeParts hd he := by
  refine le_antisymm (sup_le ((mergeParts_le_iff hb hc).2 ⟨hPQ.trans (le_mergeParts hd he), d ∪ e,
    by simp, hbd.trans subset_union_left, hce.trans subset_union_right⟩) (le_mergeParts hd he)) ?_
  obtain ⟨-, f, hf, hbf, hcf⟩ := (mergeParts_le_iff hb hc).1
    (le_sup_left : P.mergeParts hb hc ≤ P.mergeParts hb hc ⊔ Q)
  -- The part `f` of the join contains `b` and `c`, so it contains the parts `d` and `e` above them.
  exact (mergeParts_le_iff hd he).2 ⟨le_sup_right, f, hf,
    le_of_le_of_le_of_ne_bot le_sup_right hd hf hbd hbf (P.ne_bot hb),
    le_of_le_of_le_of_ne_bot le_sup_right he hf hce hcf (P.ne_bot hc)⟩

end Finset

end Finpartition
