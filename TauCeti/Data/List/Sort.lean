/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Set.Defs
public import TauCeti.Data.List.GetD
import Mathlib.Data.List.Chain

/-!
# Increasing lists and insertion sort

A weakly increasing list stays weakly increasing after appending an entry exactly when its last
entry, if any, is at most the new one. A list without repeated entries is strictly increasing
exactly when it is weakly increasing (`List.Nodup.sortedLT_iff_sortedLE`).

For a linear order, inserting two entries into a list in either order gives the same list
(`List.orderedInsert_comm`), and two lists which are permutations of each other have the same
insertion sort (`List.Perm.insertionSort_eq`). A decreasing list is lexicographically at least
every subpermutation of itself (`List.SortedGE.lex_le_of_subperm`).

## Consecutive entries of a sorted list

In a strictly increasing list the next entry is the least entry above the current one
(`List.SortedLT.isLeast_inter_Ioi_getElem_succ`), and in a weakly increasing list the last
entry is the greatest (`List.SortedLE.isGreatest_getElem_of_not_succ_lt`).

## Prefix sums of a decreasing list

The first `k` entries of a weakly decreasing list have the largest sum among all choices of `k`
of its entries (`List.SortedGE.sum_le_sum_take`).

## Lists of weakly increasing rows

A list of nonempty weakly increasing rows, for instance the rows of a semistandard tableau, is
determined by the entries of each row, counted with multiplicity (`List.eq_of_forall_getD_perm`).
If no row has repeated entries, then the set of entries of each row suffices
(`List.eq_of_forall_mem_getD`).

## Insertion sort for a relation that is not transitive

If any two entries of a list are related in one direction or the other, then the insertion sort
of the list is a chain (`List.Pairwise.isChain_insertionSort`), so some permutation of the list is
a chain (`List.Pairwise.exists_perm_isChain`). The construction is Mathlib's `List.orderedInsert`
and `List.insertionSort` from `Mathlib.Data.List.Sort`, with the permutation
`List.perm_insertionSort`; no transitivity of the relation is needed. In particular, every list
can be rearranged so that its image under a map to a total preorder is weakly increasing
(`List.exists_perm_sortedLE_map`).
-/

public section

namespace List

variable {α : Type*} [Preorder α]

/-- A list followed by one more entry is weakly increasing exactly when the list is, and its last
entry, if any, is at most the new entry. -/
theorem sortedLE_append_singleton {l : List α} {a : α} :
    (l ++ [a]).SortedLE ↔ l.SortedLE ∧ ∀ b ∈ l.getLast?, b ≤ a := by
  rw [sortedLE_iff_isChain, sortedLE_iff_isChain, isChain_append]
  cases l.getLast? <;> simp

/-- A list without repeated entries is strictly increasing exactly when it is weakly increasing. -/
theorem Nodup.sortedLT_iff_sortedLE {α : Type*} [PartialOrder α] {l : List α} (hl : l.Nodup) :
    l.SortedLT ↔ l.SortedLE := by
  rw [sortedLT_iff_nodup_and_sortedLE, and_iff_right hl]

section LinearOrder

variable {β : Type*} [LinearOrder β]

/-- A decreasing list is lexicographically at least every subpermutation of itself. -/
theorem SortedGE.lex_le_of_subperm {l s : List β} (hs : s.SortedGE) (h : l <+~ s) :
    l ≤ s := by
  induction s generalizing l with
  | nil =>
    have hl := subperm_nil.mp h
    subst l
    exact le_rfl
  | cons b s ih =>
    cases l with
    | nil =>
      exact le_of_lt ((lt_iff_lex_lt _ _).mpr .nil)
    | cons a l =>
      have hs' := sortedGE_cons.mp hs
      have hab : a ≤ b := by
        rcases mem_cons.mp (h.subset mem_cons_self) with rfl | ha
        · exact le_rfl
        · exact hs'.1 a ha
      rcases hab.lt_or_eq with hab | rfl
      · exact le_of_lt ((lt_iff_lex_lt _ _).mpr (.rel hab))
      · exact List.cons_le_cons a (ih hs'.2 ((subperm_cons _).mp h))

/-- Inserting two entries into a list in either order gives the same list. -/
theorem orderedInsert_comm (a b : β) (s : List β) :
    (s.orderedInsert (· ≤ ·) b).orderedInsert (· ≤ ·) a =
      (s.orderedInsert (· ≤ ·) a).orderedInsert (· ≤ ·) b := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  induction s with
  | nil => rcases lt_or_gt_of_ne hab with h | h <;> simp [h.le, not_le.2 h]
  | cons c s ih =>
    by_cases ha : a ≤ c <;> by_cases hb : b ≤ c
    · rcases lt_or_gt_of_ne hab with h | h <;> simp [ha, hb, h.le, not_le.2 h]
    · have hba : ¬ b ≤ a := fun h ↦ hb (h.trans ha)
      simp [ha, hb, hba]
    · have hab' : ¬ a ≤ b := fun h ↦ ha (h.trans hb)
      simp [ha, hb, hab']
    · simp [ha, hb, ih]

/-- Two lists which are permutations of each other have the same insertion sort. -/
theorem Perm.insertionSort_eq {l l' : List β} (h : l.Perm l') :
    l.insertionSort (· ≤ ·) = l'.insertionSort (· ≤ ·) :=
  Perm.eq_of_sortedLE sortedLE_insertionSort sortedLE_insertionSort
    ((perm_insertionSort _ l).trans (h.trans (perm_insertionSort _ l').symm))

end LinearOrder

section Entries

variable {l : List α}

/-- In a strictly increasing list, the entry after `l[i]` is the least entry above `l[i]`. -/
theorem SortedLT.isLeast_inter_Ioi_getElem_succ (hl : l.SortedLT) {i : ℕ}
    (h : i + 1 < l.length) : IsLeast ({x | x ∈ l} ∩ Set.Ioi l[i]) l[i + 1] := by
  refine ⟨⟨getElem_mem _, Set.mem_Ioi.2 (hl.getElem_lt_getElem_of_lt (Nat.lt_succ_self i))⟩,
    fun x ⟨hx, hix⟩ => ?_⟩
  obtain ⟨k, hk, rfl⟩ := mem_iff_getElem.1 hx
  refine hl.sortedLE.getElem_le_getElem_of_le (Nat.succ_le_of_lt (lt_of_not_ge fun hki => ?_))
  exact lt_irrefl _ ((Set.mem_Ioi.1 hix).trans_le (hl.sortedLE.getElem_le_getElem_of_le hki))

/-- In a weakly increasing list, the last entry is the greatest entry. -/
theorem SortedLE.isGreatest_getElem_of_not_succ_lt (hl : l.SortedLE) {i : ℕ} (hi : i < l.length)
    (h : ¬i + 1 < l.length) : IsGreatest {x | x ∈ l} l[i] := by
  refine ⟨getElem_mem _, fun x hx => ?_⟩
  obtain ⟨k, hk, rfl⟩ := mem_iff_getElem.1 hx
  exact hl.getElem_le_getElem_of_le (by omega)

end Entries

section Sum

variable {α : Type*} [AddCommMonoid α] [Preorder α] [AddLeftMono α]

/-- Along a weakly decreasing list `l`, the sum of a submultiset `t` of the entries is at most the
sum of the first `card t` entries. -/
theorem SortedGE.sum_le_sum_take {l : List α} (hl : l.SortedGE) {t : Multiset α} (ht : t ≤ l) :
    t.sum ≤ (l.take (Multiset.card t)).sum := by
  classical
  induction l generalizing t with
  | nil => simp [Multiset.le_zero.1 ht]
  | cons a l ih =>
    rw [sortedGE_iff_pairwise, pairwise_cons, ← sortedGE_iff_pairwise] at hl
    rw [← Multiset.cons_coe] at ht
    by_cases ha : a ∈ t
    · -- The largest entry `a` is used: remove it from both sides.
      have ht' : t.erase a ≤ l := by simpa using Multiset.erase_le_erase a ht
      rw [← Multiset.cons_erase ha, Multiset.sum_cons, Multiset.card_cons, take_succ_cons,
        sum_cons]
      exact add_le_add le_rfl (ih hl.2 ht')
    · -- Otherwise any entry `b` of `t` is at most `a`, which takes its place.
      rw [Multiset.le_cons_of_notMem ha] at ht
      rcases Multiset.empty_or_exists_mem t with rfl | ⟨b, hb⟩
      · simp
      have ht' : t.erase b ≤ l := (Multiset.erase_le b t).trans ht
      rw [← Multiset.cons_erase hb, Multiset.sum_cons, Multiset.card_cons, take_succ_cons,
        sum_cons]
      exact add_le_add (hl.1 b (Multiset.mem_coe.1 (Multiset.mem_of_le ht hb))) (ih hl.2 ht')

end Sum

section Rows

variable {β : Type*} [PartialOrder β] {T₁ T₂ : List (List β)}

/-- Two lists of nonempty weakly increasing rows with the same entries in each row, counted with
multiplicity, are equal. Rows beyond the last one are read as empty. -/
theorem eq_of_forall_getD_perm (hnil₁ : [] ∉ T₁) (hnil₂ : [] ∉ T₂)
    (hsort₁ : ∀ row ∈ T₁, row.SortedLE) (hsort₂ : ∀ row ∈ T₂, row.SortedLE)
    (h : ∀ i, (T₁.getD i []).Perm (T₂.getD i [])) : T₁ = T₂ :=
  eq_of_forall_getD_eq hnil₁ hnil₂ fun i =>
    (h i).eq_of_sortedLE (getD_of_forall_mem sortedLE_nil hsort₁ i)
      (getD_of_forall_mem sortedLE_nil hsort₂ i)

/-- Two lists of nonempty weakly increasing rows, none of which has repeated entries, are equal if
they have the same set of entries in each row. An entry may occur in several rows, and rows beyond
the last one are read as empty. -/
theorem eq_of_forall_mem_getD (hnil₁ : [] ∉ T₁) (hnil₂ : [] ∉ T₂)
    (hsort₁ : ∀ row ∈ T₁, row.SortedLE) (hsort₂ : ∀ row ∈ T₂, row.SortedLE)
    (hnodup₁ : ∀ row ∈ T₁, row.Nodup) (hnodup₂ : ∀ row ∈ T₂, row.Nodup)
    (h : ∀ i a, a ∈ T₁.getD i [] ↔ a ∈ T₂.getD i []) : T₁ = T₂ :=
  eq_of_forall_getD_perm hnil₁ hnil₂ hsort₁ hsort₂ fun i =>
    (perm_ext_iff_of_nodup (getD_of_forall_mem nodup_nil hnodup₁ i)
      (getD_of_forall_mem nodup_nil hnodup₂ i)).mpr (h i)

end Rows

section Chain

variable {γ : Type*} {R : γ → γ → Prop}

/-- Inserting `x` with `List.orderedInsert` into a chain whose entries are each related to `x` in
one direction or the other gives a chain. -/
theorem IsChain.orderedInsert [DecidableRel R] {x : γ} {l : List γ} (hl : l.IsChain R)
    (h : ∀ a ∈ l, R x a ∨ R a x) : (l.orderedInsert R x).IsChain R := by
  induction l with
  | nil =>
    rw [orderedInsert_nil]
    exact isChain_singleton x
  | cons a t ih =>
    rw [orderedInsert_cons]
    split_ifs with hxa
    · exact hl.cons (by simpa using hxa)
    · have hax := (h a mem_cons_self).resolve_left hxa
      refine (ih (List.isChain_cons.1 hl).2 fun b hb => h b (mem_cons_of_mem a hb)).cons ?_
      cases t with
      | nil => simpa using hax
      | cons c t =>
        rw [orderedInsert_cons]
        split_ifs
        · simpa using hax
        · simpa using (List.isChain_cons.1 hl).1

/-- If any two entries of a list are related by `R` in one direction or the other, then the
insertion sort of the list for `R` is a chain for `R`. -/
theorem Pairwise.isChain_insertionSort [DecidableRel R] {l : List γ}
    (hl : l.Pairwise fun a b => R a b ∨ R b a) : (l.insertionSort R).IsChain R := by
  induction hl with
  | nil =>
    rw [insertionSort_nil]
    exact isChain_nil
  | @cons x t hx _ ih =>
    rw [insertionSort_cons]
    exact ih.orderedInsert fun a ha => hx a ((perm_insertionSort R t).subset ha)

/-- If any two entries of a list are related by `R` in one direction or the other, then some
permutation of the list is a chain for `R`. -/
theorem Pairwise.exists_perm_isChain {l : List γ} (hl : l.Pairwise fun a b => R a b ∨ R b a) :
    ∃ l', l' ~ l ∧ l'.IsChain R := by
  classical
  exact ⟨l.insertionSort R, perm_insertionSort R l, hl.isChain_insertionSort⟩

/-- Every list can be rearranged so that its image under a map `f` to a total preorder is weakly
increasing. For instance, taking `f = toLex`, the entries of a list of pairs can be listed in
lexicographic order. -/
theorem exists_perm_sortedLE_map {δ : Type*} [Preorder δ] [@Std.Total δ (· ≤ ·)] (f : γ → δ)
    (l : List γ) :
    ∃ l', l' ~ l ∧ (l'.map f).SortedLE := by
  obtain ⟨l', hperm, hl'⟩ := (pairwise_of_forall (R := fun a b => f a ≤ f b ∨ f b ≤ f a)
    fun a b => Std.Total.total (f a) (f b)).exists_perm_isChain (l := l)
  exact ⟨l', hperm, sortedLE_iff_isChain.mpr ((isChain_map f).mpr hl')⟩

end Chain

end List
