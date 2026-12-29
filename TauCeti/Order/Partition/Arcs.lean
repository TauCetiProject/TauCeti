/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Dilworth.Matching
public import TauCeti.Order.Partition.FormPerm
public import TauCeti.Order.Partition.Pairing
public import TauCeti.Order.Partition.Setoid
import Mathlib.Order.Interval.Finset.Basic
import TauCeti.Logic.Relation
import TauCeti.Order.Partition.Finpartition

/-!
# The arcs of a finite partition in a linear order

Let `P` be a partition of a finite set `s` of points of a linear order. Its *arcs* are the pairs
`(a, b)` of consecutive points of a part: `a < b` lie in the same part, and no point of that part
lies strictly between them. Drawing `s` on a line and joining the two points of every arc gives
the arc diagram of `P`. When all parts have two elements, the arcs are the ordered pairs
`Finpartition.orderedPairs` of the pairing (`Finpartition.IsPairing.arcs_eq_orderedPairs`).

Every point is the left end of at most one arc and the right end of at most one arc, so the arcs
form an order matching of `s` for `<` (`Finset.IsOrderMatching`). Conversely, a set `C` of pairs
generates an equivalence relation, whose classes cut `s` into a partition,
`Finpartition.ofPairs s C` (see `TauCeti/Order/Partition/Setoid.lean`). These two constructions are
inverse to each other (`Finpartition.equivIsOrderMatching`): set partitions of `s` are the same as
order matchings of the chain `s`. A partition with `k` arcs has `#s - k` parts, since every part has
one point, its largest, that starts no arc.

Order matchings of the chain `Fin m` are the placements of nonattacking rooks on a staircase
board, so this is the bijection which shows that the rook numbers of a staircase are Stirling
numbers of the second kind; see `TauCeti/Combinatorics/Enumerative/Rook/Staircase.lean`.

## Main definitions

* `Finpartition.arcs P`: the pairs of consecutive points of the parts of `P`.
* `Finpartition.equivIsOrderMatching`: the partitions of `s` correspond to the order matchings of
  `s` for `<`.

## Main results

* `Finpartition.mem_arcs_iff_formPerm_apply_eq`: the arcs are the pairs `(a, P.formPerm a)` with
  `a < P.formPerm a`.
* `Finpartition.card_arcs_add_card_parts`: the numbers of arcs and of parts add up to `#s`.
* `Finpartition.ofPairs_arcs`, `Finpartition.arcs_ofPairs`: the two constructions are inverse to
  each other.
* `Finpartition.bijOn_ofPairs`: order matchings with `k` pairs correspond to partitions with
  `#s - k` parts.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Corollary 2.4.2 and its combinatorial proof, pp. 235–236.
-/

public section

open Finset Relation

namespace Finpartition

/-! ### Arcs -/

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- The arcs of a partition of a finite set of points of a linear order: the pairs `(a, b)` of
consecutive points of a part, that is, `a < b` lie in the same part and no point of that part lies
strictly between them. -/
def arcs (P : Finpartition s) : Finset (α × α) :=
  {e ∈ s ×ˢ s | e.2 ∈ P.part e.1 ∧ e.1 < e.2 ∧ ∀ w ∈ P.part e.1, e.1 < w → e.2 ≤ w}

/-- `(a, b)` is an arc when `b` is the least point of the part of `a` above `a`. -/
@[simp]
theorem mem_arcs {P : Finpartition s} {a b : α} :
    (a, b) ∈ P.arcs ↔ b ∈ P.part a ∧ a < b ∧ ∀ w ∈ P.part a, a < w → b ≤ w := by
  rw [arcs, mem_filter, mem_product, and_iff_right_iff_imp]
  exact fun h ↦ ⟨P.part_nonempty.1 ⟨b, h.1⟩, P.part_subset a h.1⟩

/-- The arcs are the steps of the permutation `P.formPerm` that move a point up: `P.formPerm` runs
through each part in increasing cyclic order. -/
theorem mem_arcs_iff_formPerm_apply_eq {P : Finpartition s} {a b : α} :
    (a, b) ∈ P.arcs ↔ a < b ∧ P.formPerm a = b := by
  by_cases ha : a ∈ s
  · rw [mem_arcs, P.formPerm_apply_eq_iff ha]
    grind
  · rw [mem_arcs, P.formPerm_apply_of_notMem ha, P.part_eq_empty.2 ha]
    grind

/-- The partition into singletons has no arcs. -/
@[simp]
theorem arcs_bot : (⊥ : Finpartition s).arcs = ∅ :=
  eq_empty_of_forall_notMem fun ⟨a, b⟩ h ↦ by
    obtain ⟨hab, h⟩ := mem_arcs_iff_formPerm_apply_eq.1 h
    rw [formPerm_bot, Equiv.Perm.one_apply] at h
    exact hab.ne h

/-- The arcs of a pairing are its ordered pairs: each part `{a, b}` with `a < b` has the single arc
`(a, b)`. -/
theorem IsPairing.arcs_eq_orderedPairs {P : Finpartition s} (hP : P.IsPairing) :
    P.arcs = P.orderedPairs := by
  ext ⟨a, b⟩
  rw [mem_arcs, mem_orderedPairs]
  refine ⟨fun ⟨hb, hab, _⟩ ↦ ⟨hab, ?_⟩, fun ⟨hab, h⟩ ↦ ?_⟩
  · -- The part of `a` has two points, so it is `{a, b}`.
    have ha := P.part_nonempty.1 ⟨b, hb⟩
    have hsub : {a, b} ⊆ P.part a := insert_subset (P.mem_part ha) (singleton_subset_iff.2 hb)
    rw [eq_of_subset_of_card_le hsub (by rw [isPairing_iff_part.1 hP a ha, card_pair hab.ne])]
    exact P.part_mem.2 ha
  · rw [P.part_eq_of_mem h (mem_insert_self a _)]
    exact ⟨mem_insert_of_mem (mem_singleton_self b), hab, fun w hw haw ↦
      (mem_insert.1 hw).elim (absurd · haw.ne') fun h ↦ (mem_singleton.1 h).ge⟩

/-- The arcs of a partition of `s` form an order matching of `s`: every point is the left end of at
most one arc and the right end of at most one arc. -/
theorem isOrderMatching_arcs (P : Finpartition s) : s.IsOrderMatching (· < ·) P.arcs where
  fst_mem _ he := (mem_product.1 (mem_filter.1 he).1).1
  snd_mem _ he := (mem_product.1 (mem_filter.1 he).1).2
  rel _ he := (mem_arcs.1 he).2.1
  injOn_fst e he f hf h := Prod.ext h <| by
    rw [← (mem_arcs_iff_formPerm_apply_eq.1 he).2, ← (mem_arcs_iff_formPerm_apply_eq.1 hf).2, h]
  injOn_snd e he f hf h := Prod.ext (P.formPerm.injective <| by
    rw [(mem_arcs_iff_formPerm_apply_eq.1 he).2, (mem_arcs_iff_formPerm_apply_eq.1 hf).2, h]) h

/-- **Arcs and parts.** The numbers of arcs and of parts of a partition of `s` add up to the number
of points of `s`: each point starts an arc, except for the largest point of each part. -/
theorem card_arcs_add_card_parts (P : Finpartition s) : #P.arcs + #P.parts = #s := by
  -- Count the points that `P.formPerm` moves up, and those that it does not.
  have harcs : #P.arcs = #{a ∈ s | a < P.formPerm a} := by
    refine card_nbij Prod.fst (fun e he ↦ ?_) P.isOrderMatching_arcs.injOn_fst fun a ha ↦ ?_
    · have h := mem_arcs_iff_formPerm_apply_eq.1 (show (e.1, e.2) ∈ P.arcs from he)
      exact mem_filter.2 ⟨P.isOrderMatching_arcs.fst_mem he, h.2 ▸ h.1⟩
    · exact ⟨(a, P.formPerm a), mem_arcs_iff_formPerm_apply_eq.2 ⟨(mem_filter.1 ha).2, rfl⟩, rfl⟩
  -- A point that is not moved up is the largest point of its part.
  have hmax {a : α} (ha : a ∈ s) (h : ¬ a < P.formPerm a) : ∀ w ∈ P.part a, w ≤ a := fun w hw ↦
    (((P.formPerm_apply_eq_iff ha).1 rfl).2.2 (not_lt.1 h) w hw).2
  have hparts : #{a ∈ s | ¬ a < P.formPerm a} = #P.parts := by
    rw [← P.card_filter_forall_mem_part_le]
    exact congrArg card (filter_congr fun a ha ↦
      ⟨hmax ha, fun h ↦ not_lt.2 (h _ (P.formPerm_apply_mem_part ha))⟩)
  rw [harcs, ← hparts, card_filter_add_card_filter_not]

/-! ### Partitions and order matchings -/

/-- The first of two points of the same part is joined to the second by a chain of arcs. -/
theorem reflTransGen_arcs {P : Finpartition s} {a b : α} (h : b ∈ P.part a) (hab : a ≤ b) :
    ReflTransGen (fun x y ↦ (x, y) ∈ P.arcs) a b := by
  -- The arcs inside the part of `a` are the covers in the subtype of its points.
  have ha := P.part_nonempty.1 ⟨b, h⟩
  let : LocallyFiniteOrder {x // x ∈ P.part a} := Fintype.toLocallyFiniteOrder
  have hle : (⟨a, P.mem_part ha⟩ : {x // x ∈ P.part a}) ≤ ⟨b, h⟩ := hab
  refine ReflTransGen.lift Subtype.val (fun x y hxy ↦ ?_) _ _ (le_iff_reflTransGen_covBy.1 hle)
  refine mem_arcs.2 ?_
  rw [P.part_eq_of_mem (P.part_mem.2 ha) x.property]
  exact ⟨y.property, hxy.1, fun w hw hxw ↦
    not_lt.1 fun hwy ↦ hxy.2 (show x < ⟨w, hw⟩ from hxw) hwy⟩

/-- A partition of `s` is generated by its arcs. -/
@[simp]
theorem ofPairs_arcs (P : Finpartition s) : ofPairs s P.arcs = P := by
  refine (ofPairs_le fun e he ↦ (mem_arcs.1 he).1).antisymm
    (le_iff_forall_part_subset.2 fun a b h ↦ mem_part_ofPairs.2 ?_)
  refine ⟨P.part_nonempty.1 ⟨b, h⟩, P.part_subset a h, ?_⟩
  rcases le_total a b with hab | hab
  · exact reflTransGen_le_eqvGen _ _ _ (reflTransGen_arcs h hab)
  · exact .symm _ _ (reflTransGen_le_eqvGen _ _ _ (reflTransGen_arcs (P.mem_part_comm.1 h) hab))

/-- The arcs of the partition generated by an order matching of `s` are the pairs of the
matching. -/
@[simp]
theorem arcs_ofPairs {C : Finset (α × α)} (hC : s.IsOrderMatching (· < ·) C) :
    (ofPairs s C).arcs = C := by
  -- Chains of pairs of `C` go up, so related points `a < b` are joined by a chain from `a` to `b`.
  have hle {a b : α} (h : ReflTransGen (fun x y ↦ (x, y) ∈ C) a b) : a ≤ b :=
    reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ h ↦ (hC.rel h).le) _ _ h
  have hchain {a b : α} (hab : a < b) (h : EqvGen (fun x y ↦ (x, y) ∈ C) a b) :
      ∃ c, (a, c) ∈ C ∧ c ≤ b := by
    have hunique : Relator.BiUnique fun x y ↦ (x, y) ∈ C :=
      ⟨fun _ _ _ h h' ↦ congrArg Prod.fst (hC.injOn_snd h h' rfl),
        fun _ _ _ h h' ↦ congrArg Prod.snd (hC.injOn_fst h h' rfl)⟩
    rcases (eqvGen_iff_reflTransGen_or hunique).1 h with h | h
    · obtain rfl | ⟨c, hac, hcb⟩ := h.cases_head
      · exact absurd hab (lt_irrefl _)
      · exact ⟨c, hac, hle hcb⟩
    · exact absurd (hle h) hab.not_ge
  ext ⟨a, b⟩
  simp only [mem_arcs, mem_part_ofPairs]
  refine ⟨fun ⟨⟨ha, _, h⟩, hab, hmin⟩ ↦ ?_, fun h ↦
    ⟨⟨hC.fst_mem h, hC.snd_mem h, .rel _ _ h⟩, hC.rel h, fun w hw haw ↦ ?_⟩⟩
  · obtain ⟨c, hac, hcb⟩ := hchain hab h
    obtain rfl := hcb.antisymm (hmin c ⟨ha, hC.snd_mem hac, .rel _ _ hac⟩ (hC.rel hac))
    exact hac
  · obtain ⟨c, hac, hcw⟩ := hchain haw hw.2.2
    exact (congrArg Prod.snd (hC.injOn_fst h hac rfl)).trans_le hcw

/-- **Set partitions are order matchings of a chain.** The partitions of a finite set `s` of
points of a linear order correspond to the order matchings of `s` for `<`: a partition goes to its
arcs, and a matching to the partition it generates. -/
noncomputable def equivIsOrderMatching :
    Finpartition s ≃ {C : Finset (α × α) // s.IsOrderMatching (· < ·) C} where
  toFun P := ⟨P.arcs, P.isOrderMatching_arcs⟩
  invFun C := ofPairs s C
  left_inv := ofPairs_arcs
  right_inv C := Subtype.ext (arcs_ofPairs C.property)

@[simp]
theorem coe_equivIsOrderMatching_apply (P : Finpartition s) :
    (equivIsOrderMatching P : Finset (α × α)) = P.arcs := (rfl)

@[simp]
theorem equivIsOrderMatching_symm_apply
    (C : {C : Finset (α × α) // s.IsOrderMatching (· < ·) C}) :
    equivIsOrderMatching.symm C = ofPairs s (C : Finset (α × α)) := (rfl)

/-- The partition generated by an order matching of `s` with `k` pairs has `#s - k` parts. -/
theorem card_add_card_parts_ofPairs {C : Finset (α × α)} (hC : s.IsOrderMatching (· < ·) C) :
    #C + #(ofPairs s C).parts = #s := by
  rw [← card_arcs_add_card_parts (ofPairs s C), arcs_ofPairs hC]

/-- **Order matchings with `k` pairs are partitions with `#s - k` parts.** Sending a set of pairs to
the partition of `s` that it generates is a bijection from the order matchings of `s` with `k`
pairs onto the partitions of `s` whose number of parts, added to `k`, is `#s`. -/
theorem bijOn_ofPairs (s : Finset α) (k : ℕ) :
    Set.BijOn (ofPairs s) {C | s.IsOrderMatching (· < ·) C ∧ #C = k}
      {P | k + #P.parts = #s} := by
  refine ⟨fun C ⟨hC, hk⟩ ↦ hk ▸ card_add_card_parts_ofPairs hC, fun C hC D hD h ↦ ?_,
    fun P hP ↦ ⟨P.arcs, ⟨P.isOrderMatching_arcs, ?_⟩, P.ofPairs_arcs⟩⟩
  · rw [← arcs_ofPairs hC.1, h, arcs_ofPairs hD.1]
  · have := P.card_arcs_add_card_parts
    have : k + #P.parts = #s := hP
    omega

end Finpartition
