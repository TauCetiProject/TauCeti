/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort

/-!
# Sorting multisets

A list is the sorted form of a multiset exactly when it is sorted and has that multiset as its
underlying multiset. This is how a stored list of numbers is checked against the sorting of a
multiset of computed values.

If every element of a multiset `s` precedes every element of a multiset `t`, then sorting `s + t`
lists the sorted elements of `s` followed by the sorted elements of `t`. This is how an ordered
monomial over an ordered disjoint union of index sets splits into a product of ordered monomials
over the two pieces.

Sorting `a ::ₘ s` inserts `a` into the sorted list of `s` at its place. This is how a generator
multiplied onto an ordered monomial moves into position.

In a commutative monoid, a product over the sorted list of a multiset, possibly filtered, is the
product over the multiset itself.

For a multiset without duplicates, a product (or sum) over its increasing enumeration except at
one index is the product (or sum) over the multiset with the corresponding element erased
(`Multiset.Nodup.prod_erase_orderEmbOfFin`, `Multiset.Nodup.sum_erase_orderEmbOfFin`).

Mapping a sorted multiset by a function preserving its sorting relation on the multiset gives
the sorted image, even when distinct elements merge. In particular, a monotone function maps an
increasing sort to the increasing sort of its image. This reindexes ordered monomials.

In a linear order, the decreasing sort of a multiset is the reverse of its increasing sort.
-/

public section

namespace Multiset

variable {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r]
  [Std.Total r]

/-- Sorting the sum of two multisets, every element of the first related to every element of the
second, appends the two sorted lists. -/
theorem sort_add {s t : Multiset α} (h : ∀ a ∈ s, ∀ b ∈ t, r a b) :
    (s + t).sort r = s.sort r ++ t.sort r := by
  refine List.Perm.eq_of_pairwise' (r := r) (pairwise_sort _ _) ?_ ?_
  · exact List.pairwise_append.2 ⟨pairwise_sort _ _, pairwise_sort _ _,
      fun a ha b hb ↦ h a ((mem_sort _).1 ha) b ((mem_sort _).1 hb)⟩
  · rw [← coe_eq_coe, ← coe_add, sort_eq, sort_eq, sort_eq]

/-- A list is the sorted form of a multiset exactly when it is sorted and its underlying multiset
is the given one. -/
theorem eq_sort_iff {l : List α} {s : Multiset α} :
    l = s.sort r ↔ l.Pairwise r ∧ (l : Multiset α) = s := by
  constructor
  · rintro rfl
    exact ⟨pairwise_sort _ _, sort_eq _ _⟩
  · rintro ⟨hl, rfl⟩
    exact (List.mergeSort_eq_self r hl).symm

/-- Sorting a multiset with one more element inserts that element into the sorted list. -/
theorem sort_cons_eq_orderedInsert (a : α) (s : Multiset α) :
    (a ::ₘ s).sort r = (s.sort r).orderedInsert r a :=
  Quot.inductionOn s fun l => by simp [List.mergeSort_eq_insertionSort]

/-- In a commutative monoid, the product over the sorted list of a multiset is the product over
the multiset. -/
@[to_additive (attr := simp) /-- In an additive commutative monoid, the sum over the sorted list
of a multiset is the sum over the multiset. -/]
theorem prod_map_sort {M : Type*} [CommMonoid M] (g : α → M) (s : Multiset α) :
    ((s.sort r).map g).prod = (s.map g).prod := by
  rw [← prod_coe, ← map_coe, sort_eq]

/-- In a commutative monoid, the product over a filter of the sorted list of a multiset is the
product over the same filter of the multiset. -/
@[to_additive (attr := simp) /-- In an additive commutative monoid, the sum over a filter of the
sorted list of a multiset is the sum over the same filter of the multiset. -/]
theorem prod_map_filter_sort {M : Type*} [CommMonoid M] (p : α → Prop) [DecidablePred p]
    (g : α → M) (s : Multiset α) :
    (((s.sort r).filter p).map g).prod = ((s.filter p).map g).prod := by
  rw [← prod_coe, ← map_coe, ← filter_coe, sort_eq]

/-- In a linear order, reversing the decreasing sort of a multiset gives its increasing sort. -/
@[simp]
theorem reverse_sort_ge {β : Type*} [LinearOrder β] (s : Multiset β) :
    (s.sort (· ≥ ·)).reverse = s.sort :=
  ((eq_sort_iff _).2 ⟨List.pairwise_reverse.2 (pairwise_sort _ _), by
    rw [coe_reverse, sort_eq]⟩)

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

/-- The product over all but one index of the increasing enumeration of a multiset without
duplicates is the product over the multiset with the corresponding element erased. -/
@[to_additive /-- The sum over all but one index of the increasing enumeration of a multiset
without duplicates is the sum over the multiset with the corresponding element erased. -/]
theorem Nodup.prod_erase_orderEmbOfFin [LinearOrder α] {s : Multiset α} (hs : s.Nodup)
    {n : ℕ} (h : s.toFinset.card = n) (p : Fin n) {M : Type*} [CommMonoid M] (f : α → M) :
    ∏ q ∈ Finset.univ.erase p, f (s.toFinset.orderEmbOfFin h q) =
      ((s.erase (s.toFinset.orderEmbOfFin h p)).map f).prod := by
  have he := Finset.prod_map (Finset.univ.erase p) (s.toFinset.orderEmbOfFin h).toEmbedding f
  rw [Finset.map_erase, Finset.map_orderEmbOfFin_univ] at he
  refine he.symm.trans ?_
  rw [Finset.prod_eq_multiset_prod, Finset.erase_val, toFinset_val, hs.dedup,
    RelEmbedding.coe_toEmbedding]

end Multiset
