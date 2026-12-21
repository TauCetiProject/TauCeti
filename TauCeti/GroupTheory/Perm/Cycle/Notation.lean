/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Disjoint cycle notation

A permutation with finite support is written in *disjoint cycle notation* as a list of cycles, each
cycle a list of points traversed in order, such that no point is listed twice and every cycle has
at least two points. Fixed points are omitted, and the identity is the empty list of cycles. The
cycle `l` denotes `List.formPerm l`, sending each listed point to the next and the last back to
the first, and the notation denotes the product of its cycles. The cycles are
disjoint, so they commute and the product does not depend on their order.

`Equiv.Perm.IsCycleNotation σ p` says that `p` is a disjoint cycle notation for `σ`. A permutation
has a disjoint cycle notation if and only if its support is finite, and in particular every
permutation of a finite type has one. Reversing every cycle gives a notation for the inverse,
concatenating notations of disjoint permutations writes their product, and permuting the cycles
preserves the notation. On a finite type, the lengths of the listed cycles are the cycle type of
`σ`, the listed points are its support, and the full cycle partition of `σ` is recovered by padding
the lengths with one part equal to one for each point not listed.

## Main definitions

* `Equiv.Perm.IsCycleNotation`: `p` is a disjoint cycle notation for `σ`.

## Main results

* `List.Nodup.isChain_iff_forall_formPerm_inv`: a list without repetitions is a chain exactly
  when the cyclic predecessor of each nonfirst entry is related to that entry.
* `List.formPerm_map_subtypeVal`: mapping a list of subtype elements by `Subtype.val` forms the
  extension by the identity of `List.formPerm`.
* `Equiv.Perm.cycleOf_eq_self_iff`: the cycle of `k` in `σ` equals `σ` exactly when every moved
  point lies in the cycle of `k`.
* `Equiv.Perm.IsCycleOn.cycleOf_eq` and `Equiv.Perm.IsCycleOn.formPerm_toList`: for a permutation
  cyclic on a set containing its support, the cycle and formed cycle-list permutation of any point
  in the set recover the permutation itself.
* `Equiv.Perm.IsCycleNotation.mul`: concatenating disjoint cycle notations of disjoint permutations
  writes their product.
* `Equiv.Perm.IsCycleNotation.perm`: permuting the order of cycles preserves disjoint cycle
  notation.
* `Equiv.Perm.IsCycleNotation.inv`: reversing every cycle writes the inverse.
* `Equiv.Perm.exists_isCycleNotation_iff`: a permutation has a disjoint cycle notation if and only
  if its support is finite.
* `Equiv.Perm.exists_isCycleNotation`: every permutation of a finite type has a disjoint cycle
  notation.
* `Equiv.Perm.IsCycleNotation.cycleType_eq`: the cycle type is the multiset of listed lengths.
* `Equiv.Perm.IsCycleNotation.parts_partition_eq`: the full cycle partition is the listed
  lengths padded by fixed points.

## References

The proof of `Equiv.Perm.IsCycleNotation.cycleType_eq` follows the cycle-type computation in the
construction half of Mathlib's `Equiv.Perm.exists_with_cycleType_iff`
(`Mathlib/GroupTheory/Perm/Cycle/PossibleTypes.lean`).
-/

public section

namespace List

variable {α : Type*} [DecidableEq α]

/-- In a list without repetitions, consecutive entries are related exactly when the
predecessor of each nonfirst entry in the associated cyclic permutation is related to that entry
by `r`. -/
theorem Nodup.isChain_iff_forall_formPerm_inv {r : α → α → Prop} {a : α} {l : List α}
    (hl : (a :: l).Nodup) :
    (a :: l).IsChain r ↔ ∀ x ∈ a :: l, x ≠ a → r ((a :: l).formPerm⁻¹ x) x := by
  rw [isChain_iff_getElem]
  constructor
  · intro h x hx hxa
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
    cases i with
    | zero => simp at hxa
    | succ i =>
      simpa [← formPerm_apply_lt_getElem (a :: l) hl i hi] using h i hi
  · intro h i hi
    have hne : (a :: l)[i + 1] ≠ a := fun heq ↦ (nodup_cons.mp hl).1 (heq ▸ getElem_mem _)
    simpa [← formPerm_apply_lt_getElem (a :: l) hl i hi] using
      h (a :: l)[i + 1] (getElem_mem _) hne

/-- Mapping a list of elements of a subtype by `Subtype.val` forms the permutation obtained by
extending `l.formPerm` by the identity outside the subtype. -/
theorem formPerm_map_subtypeVal {P : α → Prop} [DecidablePred P] (l : List (Subtype P)) :
    (l.map Subtype.val).formPerm = Equiv.Perm.ofSubtype l.formPerm := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      simp only [map_cons, formPerm_cons_cons, map_mul, Equiv.Perm.ofSubtype_swap_eq]
      rw [← map_cons, ih]

end List

namespace Equiv.Perm

section CycleOf

/-- The cycle of `k` in `σ` equals `σ` itself if and only if every point moved by `σ` lies in the
cycle of `k`. -/
theorem cycleOf_eq_self_iff {α : Type*} {σ : Perm α} [DecidableRel σ.SameCycle] {k : α} :
    σ.cycleOf k = σ ↔ ∀ x, σ x ≠ x → σ.SameCycle k x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Equiv.ext fun x ↦ ?_⟩
  · by_contra hsc
    exact hx (h ▸ cycleOf_apply_of_not_sameCycle hsc)
  · by_cases hx : σ x = x
    · rw [cycleOf_apply, hx, ite_self]
    · exact (h x hx).cycleOf_apply

/-- For a permutation cyclic on a set containing all of its moved points, the cycle of any point in
the set is the permutation itself. This also holds when the set is a singleton, where both sides
are the identity. -/
theorem IsCycleOn.cycleOf_eq {α : Type*} {σ : Perm α} [DecidableRel σ.SameCycle] {s : _root_.Set α}
    (hσ : σ.IsCycleOn s) (hs : {x | σ x ≠ x} ⊆ s) {k : α} (hk : k ∈ s) :
    σ.cycleOf k = σ :=
  cycleOf_eq_self_iff.mpr fun _ hx ↦ hσ.2 hk (hs hx)

/-- For a permutation cyclic on a set containing all of its moved points, forming a permutation from
the cycle list of any point in the set recovers the original permutation. This also holds when the
set is a singleton, where the list is empty. -/
theorem IsCycleOn.formPerm_toList {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    {s : _root_.Set α} (hσ : σ.IsCycleOn s) (hs : {x | σ x ≠ x} ⊆ s) {k : α} (hk : k ∈ s) :
    (σ.toList k).formPerm = σ := by
  rw [Perm.formPerm_toList]
  exact hσ.cycleOf_eq hs hk

end CycleOf

open List

variable {α : Type*} [DecidableEq α]

/-- `p` is a **disjoint cycle notation** for `σ`: no point is listed twice, every listed cycle has
at least two points, and `σ` is the product of the cycles `List.formPerm l` for `l ∈ p`. Fixed
points of `σ` are not listed, and the identity is written as the empty list. -/
structure IsCycleNotation (σ : Perm α) (p : List (List α)) : Prop where
  /-- No point is listed twice. -/
  nodup_flatten : p.flatten.Nodup
  /-- Every listed cycle has at least two points. -/
  two_le_length : ∀ l ∈ p, 2 ≤ l.length
  /-- The permutation is the product of the listed cycles. -/
  prod_map_formPerm : (p.map formPerm).prod = σ

/-- The empty list of cycles writes exactly the identity. -/
@[simp]
theorem isCycleNotation_nil_iff {σ : Perm α} : σ.IsCycleNotation [] ↔ σ = 1 :=
  ⟨fun h ↦ h.prod_map_formPerm.symm, fun h ↦ ⟨nodup_nil, by simp, by simp [h]⟩⟩

/-- A single listed cycle writes `σ` exactly when it has no repetitions, has length at least two,
and forms `σ`. -/
@[simp]
theorem isCycleNotation_singleton_iff {σ : Perm α} {l : List α} :
    σ.IsCycleNotation [l] ↔ l.Nodup ∧ 2 ≤ l.length ∧ l.formPerm = σ :=
  ⟨fun h ↦ ⟨by simpa using h.nodup_flatten, h.two_le_length l (mem_singleton_self l),
      by simpa using h.prod_map_formPerm⟩,
    fun ⟨hn, h2, hf⟩ ↦ ⟨by simpa using hn, by simpa using h2, by simpa using hf⟩⟩

namespace IsCycleNotation

variable {σ : Perm α} {p : List (List α)}

/-- Every listed cycle lists distinct points. -/
theorem nodup (h : σ.IsCycleNotation p) {l : List α} (hl : l ∈ p) : l.Nodup :=
  (List.nodup_flatten.mp h.nodup_flatten).1 l hl

/-- The listed cycles are disjoint permutations. -/
theorem pairwise_disjoint (h : σ.IsCycleNotation p) : (p.map formPerm).Pairwise Disjoint := by
  rw [pairwise_map]
  refine (List.nodup_flatten.mp h.nodup_flatten).2.imp_of_mem fun hl hl' hd ↦ ?_
  exact (formPerm_disjoint_iff (h.nodup hl) (h.nodup hl') (h.two_le_length _ hl)
    (h.two_le_length _ hl')).mpr hd

/-- Every listed cycle is a cycle. -/
theorem isCycle_formPerm (h : σ.IsCycleNotation p) {l : List α} (hl : l ∈ p) :
    l.formPerm.IsCycle :=
  List.isCycle_formPerm (h.nodup hl) (h.two_le_length l hl)

/-- Dropping the first cycle of a disjoint cycle notation leaves a notation for the product of the
remaining cycles. -/
theorem of_cons {l : List α} (h : σ.IsCycleNotation (l :: p)) :
    (p.map formPerm).prod.IsCycleNotation p :=
  ⟨(nodup_append.mp (flatten_cons ▸ h.nodup_flatten)).2.1,
    fun l' hl' ↦ h.two_le_length l' (mem_cons_of_mem _ hl'), rfl⟩

/-- A point is moved by `σ` exactly when it is listed. -/
theorem apply_ne_self_iff (h : σ.IsCycleNotation p) {x : α} : σ x ≠ x ↔ x ∈ p.flatten := by
  induction p generalizing σ with
  | nil => simp [isCycleNotation_nil_iff.mp h]
  | cons l p ih =>
    have hl := h.nodup (mem_cons_self ..)
    have hd : Disjoint l.formPerm (p.map formPerm).prod := by
      refine disjoint_prod_right _ fun g hg ↦ ?_
      have := h.pairwise_disjoint
      rw [map_cons, pairwise_cons] at this
      exact this.1 g hg
    have hx : l.formPerm x ≠ x ↔ x ∈ l :=
      ⟨mem_of_formPerm_apply_ne, fun hxm ↦
        (formPerm_apply_mem_ne_self_iff l hl x hxm).mpr (h.two_le_length l (mem_cons_self ..))⟩
    have hσ : σ x = x ↔ l.formPerm x = x ∧ (p.map formPerm).prod x = x := by
      rw [← h.prod_map_formPerm, map_cons, prod_cons, hd.mul_apply_eq_iff]
    rw [flatten_cons, mem_append, ← hx, ← ih h.of_cons, Ne, hσ]
    tauto

/-- Concatenating disjoint cycle notations of disjoint permutations gives a disjoint cycle notation
for their product. -/
theorem mul {τ : Perm α} {q : List (List α)} (hσ : σ.IsCycleNotation p)
    (hτ : τ.IsCycleNotation q) (hd : Disjoint σ τ) :
    (σ * τ).IsCycleNotation (p ++ q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [flatten_append, nodup_append]
    refine ⟨hσ.nodup_flatten, hτ.nodup_flatten, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    exact (hσ.apply_ne_self_iff.mpr hx) <| (hd x).resolve_right (hτ.apply_ne_self_iff.mpr hy)
  · simpa [or_imp, forall_and] using ⟨hσ.two_le_length, hτ.two_le_length⟩
  · rw [map_append, prod_append, hσ.prod_map_formPerm, hτ.prod_map_formPerm]

/-- Permuting the order of cycles preserves disjoint cycle notation. -/
theorem perm (h : σ.IsCycleNotation p) {q : List (List α)} (hpq : p.Perm q) :
    σ.IsCycleNotation q :=
  ⟨hpq.flatten.nodup_iff.mp h.nodup_flatten,
    fun l hl ↦ h.two_le_length l (hpq.mem_iff.mpr hl),
    (disjoint_prod_perm h.pairwise_disjoint (hpq.map formPerm)).symm.trans h.prod_map_formPerm⟩

/-- **Inverse in cycle notation:** reversing every cycle of a disjoint cycle notation for `σ` gives
one for `σ⁻¹`. -/
theorem inv (h : σ.IsCycleNotation p) :
    σ⁻¹.IsCycleNotation (p.map reverse) := by
  refine ⟨?_, forall_mem_map.mpr fun l hl ↦ by simpa using h.two_le_length l hl, ?_⟩
  · obtain ⟨hn, hd⟩ := List.nodup_flatten.mp h.nodup_flatten
    refine List.nodup_flatten.mpr
      ⟨forall_mem_map.mpr fun l hl ↦ nodup_reverse.mpr (hn l hl), ?_⟩
    rw [pairwise_map]
    exact hd.imp (disjoint_reverse_left.mpr <| disjoint_reverse_right.mpr ·)
  · rw [← h.prod_map_formPerm, prod_inv_reverse, map_map]
    have hcomp : formPerm ∘ reverse = (Inv.inv ∘ formPerm : List α → Perm α) :=
      funext formPerm_reverse
    rw [hcomp, ← map_map]
    exact disjoint_prod_perm
      (pairwise_map.mpr <| h.pairwise_disjoint.imp fun hd ↦ hd.inv_left.inv_right)
      (reverse_perm _).symm

/-- Extending a permutation of a subtype by the identity lifts a disjoint cycle notation by mapping
each cycle through `Subtype.val`. -/
theorem ofSubtype {P : α → Prop} [DecidablePred P] {τ : Perm (Subtype P)}
    {q : List (List (Subtype P))} (h : τ.IsCycleNotation q) :
    (Perm.ofSubtype τ).IsCycleNotation (q.map (List.map Subtype.val)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_flatten]
    exact h.nodup_flatten.map Subtype.val_injective
  · simp only [mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, length_map]
    exact h.two_le_length
  · have hcomp : formPerm ∘ List.map (Subtype.val : Subtype P → α) =
        Perm.ofSubtype ∘ formPerm := funext formPerm_map_subtypeVal
    rw [map_map, hcomp, ← map_map, List.prod_hom _ Perm.ofSubtype, h.prod_map_formPerm]

end IsCycleNotation

/-- The only disjoint cycle notation for the identity is the empty list. -/
@[simp]
theorem isCycleNotation_one_iff {p : List (List α)} : (1 : Perm α).IsCycleNotation p ↔ p = [] := by
  refine ⟨fun h ↦ eq_nil_iff_forall_not_mem.mpr fun l hl ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨x, hx⟩ := length_pos_iff_exists_mem.mp (zero_lt_two.trans_le (h.two_le_length l hl))
  exact (h.apply_ne_self_iff.mpr (mem_flatten.mpr ⟨l, hl, hx⟩)) rfl

/-- **Existence of disjoint cycle notation:** a permutation has a disjoint cycle notation if and
only if its support is finite. -/
theorem exists_isCycleNotation_iff {σ : Perm α} :
    (∃ p : List (List α), σ.IsCycleNotation p) ↔ {x | σ x ≠ x}.Finite := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hs ↦ ?_⟩
  · have hset : {x | σ x ≠ x} = {x | x ∈ p.flatten} := Set.ext fun _ ↦ hp.apply_ne_self_iff
    exact hset ▸ p.flatten.finite_toSet
  · have : Finite {x // σ x ≠ x} := hs.to_subtype
    cases nonempty_fintype {x // σ x ≠ x}
    have hfin : ∀ τ : Perm {x // σ x ≠ x}, ∃ q : List (List {x // σ x ≠ x}),
        τ.IsCycleNotation q := by
      intro τ
      induction τ using cycle_induction_on with
      | base_one => exact ⟨[], isCycleNotation_nil_iff.mpr rfl⟩
      | base_cycles τ hτ =>
        obtain ⟨x, hx⟩ := hτ.nonempty_supportFinset
        refine ⟨[τ.toList x], isCycleNotation_singleton_iff.mpr ⟨nodup_toList τ x,
          by simpa using hx, ?_⟩⟩
        rw [formPerm_toList, hτ.cycleOf_eq (mem_supportFinset_iff.mp hx)]
      | induction_disjoint τ₁ τ₂ hd _ h₁ h₂ =>
        obtain ⟨p, hp⟩ := h₁
        obtain ⟨q, hq⟩ := h₂
        exact ⟨p ++ q, hp.mul hq hd⟩
    obtain ⟨q, hq⟩ := hfin (σ.subtypePerm fun _ ↦ set_support_apply_mem)
    exact ⟨q.map (List.map Subtype.val),
      by simpa only [ofSubtype_subtypePerm _ fun _ ↦ id] using hq.ofSubtype⟩

/-- **Every permutation of a finite type has a disjoint cycle notation.** -/
theorem exists_isCycleNotation [Finite α] (σ : Perm α) :
    ∃ p : List (List α), σ.IsCycleNotation p :=
  exists_isCycleNotation_iff.mpr (Set.toFinite _)

variable [Fintype α] {σ : Perm α} {p : List (List α)}

namespace IsCycleNotation

/-- The support of a permutation is the set of listed points. -/
theorem supportFinset_eq (h : σ.IsCycleNotation p) : σ.supportFinset = p.flatten.toFinset := by
  ext x
  rw [mem_supportFinset_iff, h.apply_ne_self_iff, mem_toFinset]

/-- **The cycle type is read off a disjoint cycle notation:** it is the multiset of lengths of the
listed cycles. -/
theorem cycleType_eq (h : σ.IsCycleNotation p) : σ.cycleType = (p.map length : Multiset ℕ) := by
  rw [Equiv.Perm.cycleType_eq _ h.prod_map_formPerm
    (by simpa using fun l hl ↦ h.isCycle_formPerm hl) h.pairwise_disjoint, map_map]
  congr 1
  refine map_congr_left fun l hl ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, supportFinset_formPerm_of_nodup l (h.nodup hl)
    fun y hy ↦ by simpa [hy] using h.two_le_length l hl, toFinset_card_of_nodup (h.nodup hl)]

/-- The number of points moved by a permutation is the total length of the listed cycles. -/
theorem card_supportFinset (h : σ.IsCycleNotation p) :
    σ.supportFinset.card = (p.map length).sum := by
  rw [h.supportFinset_eq, toFinset_card_of_nodup h.nodup_flatten, length_flatten]

/-- **The full cycle partition from a disjoint cycle notation:** the lengths of the listed cycles,
padded by one part equal to one for each point that is not listed. -/
theorem parts_partition_eq (h : σ.IsCycleNotation p) :
    σ.partition.parts = (p.map length : Multiset ℕ) +
      Multiset.replicate (Fintype.card α - (p.map length).sum) 1 := by
  rw [parts_partition, h.cycleType_eq, h.card_supportFinset]

end IsCycleNotation

end Equiv.Perm
