/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Dedup
public import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Pairwise

/-!
# Sorting multisets

A list is the sorted form of a multiset exactly when it is sorted and has that multiset as its
underlying multiset (`Multiset.eq_sort_iff`). This is how a stored list of numbers is checked
against the sorting of a multiset of computed values. For instance, `n` copies of one element are
sorted as the constant list (`Multiset.sort_replicate`).

If every element of a multiset `s` precedes every element of a multiset `t`, then sorting `s + t`
lists the sorted elements of `s` followed by the sorted elements of `t` (`Multiset.sort_add`).
This is how an ordered monomial over an ordered disjoint union of index sets splits into a product
of ordered monomials over the two pieces.

Sorting `a ::ₘ s` inserts `a` into the sorted list of `s` at its place
(`Multiset.sort_cons_eq_orderedInsert`). This is how a generator multiplied onto an ordered
monomial moves into position.

Filtering commutes with sorting (`Multiset.filter_sort`), counting along the sorted list counts in
the multiset (`Multiset.countP_sort`), and in a commutative monoid a product
(or sum) over the sorted list of a multiset is the product (or sum) over the multiset itself
(`Multiset.prod_map_sort`, `Multiset.sum_map_sort`).

Reversing the list sorted with respect to the swapped relation `Function.swap r` recovers the
sorted list for `r` (`Multiset.reverse_sort_swap`); in particular, in a linear order, reversing
the decreasing sort gives the increasing sort.

Mapping a sorted multiset by a function preserving its sorting relation on the multiset gives
the sorted image, even when distinct elements merge (`Multiset.map_sort_of_imp`). In particular,
a monotone function maps an increasing sort to the increasing sort of its image, reindexing
ordered monomials.

In a linear order, the increasing sort of a multiset is weakly increasing
(`Multiset.sortedLE_sort`).

The sorted list of a multiset has as many distinct entries as the multiset
(`Multiset.length_dedup_sort`).

Sorting `n • s` repeats each entry of the sorted list of `s` `n` times in a row
(`Multiset.sort_nsmul`).
-/

public section

namespace Multiset

variable {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r]
  [Std.Total r]

/-- A list is the sorted form of a multiset exactly when it is sorted and its underlying multiset
is the given one. -/
theorem eq_sort_iff {l : List α} {s : Multiset α} :
    l = s.sort r ↔ l.Pairwise r ∧ (l : Multiset α) = s := by
  constructor
  · rintro rfl
    exact ⟨pairwise_sort _ _, sort_eq _ _⟩
  · rintro ⟨hl, rfl⟩
    rw [coe_sort, List.mergeSort_eq_self r hl]

/-- Sorting `n` copies of one element lists that element `n` times. -/
@[simp]
theorem sort_replicate (n : ℕ) (a : α) : (replicate n a).sort r = List.replicate n a :=
  ((eq_sort_iff r).2 ⟨List.pairwise_replicate_of_refl, coe_replicate n a⟩).symm

/-- Sorting the sum of two multisets, every element of the first related to every element of the
second, appends the two sorted lists. -/
theorem sort_add {s t : Multiset α} (h : ∀ a ∈ s, ∀ b ∈ t, r a b) :
    (s + t).sort r = s.sort r ++ t.sort r :=
  ((eq_sort_iff r).2 ⟨List.pairwise_append.2 ⟨pairwise_sort _ _, pairwise_sort _ _,
    fun a ha b hb ↦ h a ((mem_sort _).1 ha) b ((mem_sort _).1 hb)⟩, by
    rw [← coe_add, sort_eq, sort_eq]⟩).symm

/-- Sorting a multiset with one more element inserts that element into the sorted list. -/
theorem sort_cons_eq_orderedInsert (a : α) (s : Multiset α) :
    (a ::ₘ s).sort r = (s.sort r).orderedInsert r a :=
  Quot.inductionOn s fun l => by simp [List.mergeSort_eq_insertionSort]

/-- Filtering the sorted list of a multiset gives the sorted list of the filtered multiset. -/
@[simp]
theorem filter_sort (p : α → Prop) [DecidablePred p] (s : Multiset α) :
    (s.sort r).filter p = (s.filter p).sort r :=
  (eq_sort_iff r).2 ⟨(pairwise_sort s r).filter _, by rw [← filter_coe, sort_eq]⟩

/-- Counting the entries of the sorted list of a multiset that satisfy `p` counts the elements of
the multiset that satisfy `p`. -/
@[simp]
theorem countP_sort (p : α → Prop) [DecidablePred p] (s : Multiset α) :
    (s.sort r).countP (p ·) = countP p s := by
  rw [← coe_countP, sort_eq]

/-- In a commutative monoid, the product over the sorted list of a multiset is the product over
the multiset. -/
@[to_additive (attr := simp) /-- In an additive commutative monoid, the sum over the sorted list
of a multiset is the sum over the multiset. -/]
theorem prod_map_sort {M : Type*} [CommMonoid M] (g : α → M) (s : Multiset α) :
    ((s.sort r).map g).prod = (s.map g).prod := by
  rw [← prod_coe, ← map_coe, sort_eq]

/-- The sorted list of a multiset has as many distinct entries as the multiset. -/
@[simp]
theorem length_dedup_sort [DecidableEq α] (s : Multiset α) :
    (s.sort r).dedup.length = card s.dedup := by
  rw [← coe_card, ← coe_dedup, sort_eq]

/-- Reversing the list obtained by sorting a multiset with respect to the swapped relation gives
the sorted list for the original relation. -/
@[simp]
theorem reverse_sort_swap (s : Multiset α) :
    (s.sort (Function.swap r)).reverse = s.sort r :=
  (eq_sort_iff r).2 ⟨List.pairwise_reverse.2 (pairwise_sort s (Function.swap r)), by
    rw [coe_reverse, sort_eq]⟩

/-- Mapping a sorted multiset by a function preserving the relation on its elements gives
the sorted image, even when distinct elements have the same image. -/
theorem map_sort_of_imp {β : Type*} (r' : β → β → Prop) [DecidableRel r']
    [IsTrans β r'] [Std.Antisymm r'] [Std.Total r'] (s : Multiset α) {f : α → β}
    (hs : ∀ a ∈ s, ∀ b ∈ s, r a b → r' (f a) (f b)) :
    (s.sort r).map f = (s.map f).sort r' :=
  (eq_sort_iff r').2 ⟨List.pairwise_map.2
    ((pairwise_sort s r).imp_of_mem fun {a b} ha hb hab ↦
      hs a ((mem_sort _).1 ha) b ((mem_sort _).1 hb) hab), by
      rw [← map_coe, sort_eq]⟩

/-- Sorting `n • s` lists each entry of the sorted list of `s` `n` times in a row. -/
theorem sort_nsmul (n : ℕ) (s : Multiset α) :
    (n • s).sort r = (s.sort r).flatMap (List.replicate n) := by
  refine ((eq_sort_iff r).2 ⟨List.pairwise_flatMap.2 ⟨fun a _ ↦
    List.pairwise_replicate.2 (Or.inr ((Std.Total.total a a).elim id id)), ?_⟩, ?_⟩).symm
  · exact (pairwise_sort s r).imp fun hab x hx y hy ↦ by
      rwa [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  · conv_rhs => rw [← sort_eq s r]
    induction s.sort r with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, ← coe_add, ih, coe_replicate, ← cons_coe, ← singleton_add, nsmul_add,
        nsmul_singleton]

/-- In a linear order, the increasing sort of a multiset is weakly increasing. -/
theorem sortedLE_sort [LinearOrder α] (s : Multiset α) : (s.sort (· ≤ ·)).SortedLE :=
  (pairwise_sort s _).sortedLE

end Multiset
