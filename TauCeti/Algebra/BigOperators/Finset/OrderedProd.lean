/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.SuccPred.Nat

import TauCeti.Data.Multiset.Sort

/-!
# Ordered products over finite sets

For a family `a : ι → M` in a monoid `M`, indexed by a linear order, and a finite set `A` of
indices, `orderedProd a A` is the product of the `a i` over `i ∈ A` in increasing order of `i`.
No commutativity is needed; in a commutative monoid it is `∏ i ∈ A, a i`.

If every element of `A` is less than every element of `B`, then the ordered product over `A ∪ B` is
the product of those over `A` and `B`. In particular, inserting an index greater than all of `A`
multiplies by its value on the right, and inserting one less than all of `A` multiplies by its value
on the left. Hence, for *ordered blocks* `D j`, meaning that every
element of `D i` is less than every element of `D j` for `i < j`, the ordered product over a union
of blocks is the ordered product of the products of the blocks.

For a sequence `p : ℕ → M`, the product in decreasing order `p (t - 1) * ⋯ * p 1 * p 0` is
`descendingProd p t`. It is the ordered product of the reflected sequence, and conversely the
ordered product `p k * p (k + 1) * ⋯ * p (m - 1)` over an interval is the descending product of a
reflected sequence.

## Main definitions

* `TauCeti.orderedProd`, `TauCeti.orderedSum`: the ordered product and its additive form.
* `TauCeti.descendingProd`, `TauCeti.descendingSum`: the product `p (t - 1) * ⋯ * p 1 * p 0` of a
  sequence and its additive form.

## Main results

* `TauCeti.orderedProd_eq_prod_map_filter_finRange`: for indices in `Fin n`, the ordered product
  as a product over a sublist of `List.finRange n`.
* `TauCeti.orderedProd_eq_prod`: the comparison with `∏ i ∈ A, a i` in a commutative monoid.
* `TauCeti.orderedProd_map`: reindexing along an order embedding.
* `TauCeti.orderedProd_union`, `TauCeti.orderedProd_biUnion`: ordered products over unions of
  ordered blocks.
* `TauCeti.orderedProd_insert_of_forall_lt`, `TauCeti.orderedProd_insert_of_forall_gt`: inserting an
  index greater, respectively less, than all the others.
* `TauCeti.orderedProd_freeMonoid_of`: in the free monoid the ordered product of the letters in `A`
  is the increasing list of `A`.
* `TauCeti.commute_orderedProd`, `TauCeti.commute_descendingProd`: an element commuting with all
  factors commutes with the product.
* `TauCeti.descendingProd_eq_orderedProd`, `TauCeti.orderedProd_Ico_eq_descendingProd`: reflecting
  a sequence exchanges the two orders.
-/

public section

open Finset

namespace TauCeti

variable {ι κ M N : Type*} [LinearOrder ι] [LinearOrder κ] [Monoid M] [Monoid N]

/-- The product of `a i` over `i ∈ A`, in increasing order of `i`. -/
@[to_additive /-- The sum of `a i` over `i ∈ A`, in increasing order of `i`. -/]
def orderedProd (a : ι → M) (A : Finset ι) : M := (A.sort.map a).prod

/-- The ordered product is the product along the increasing list of the indices. -/
@[to_additive /-- The ordered sum is the sum along the increasing list of the indices. -/]
theorem orderedProd_def (a : ι → M) (A : Finset ι) : orderedProd a A = (A.sort.map a).prod := by
  rfl

/-- For indices in `Fin n`, the ordered product over `A` is the product along the sublist of
`0, 1, …, n - 1` of the elements of `A`. -/
@[to_additive /-- For indices in `Fin n`, the ordered sum over `A` is the sum along the sublist of
`0, 1, …, n - 1` of the elements of `A`. -/]
theorem orderedProd_eq_prod_map_filter_finRange {n : ℕ} (a : Fin n → M) (A : Finset (Fin n)) :
    orderedProd a A = (((List.finRange n).filter (· ∈ A)).map a).prod := by
  have h : A.sort = (List.finRange n).filter (· ∈ A) :=
    (sortedLT_sort A).eq_of_mem_iff ((List.pairwise_lt_finRange n).filter _).sortedLT
      fun i ↦ by simp
  rw [orderedProd_def, h]

/-- In a commutative monoid the ordered product is the usual product over a finite set. -/
@[to_additive /-- In a commutative additive monoid the ordered sum is the usual sum over a finite
set. -/]
theorem orderedProd_eq_prod {M : Type*} [CommMonoid M] (a : ι → M) (A : Finset ι) :
    orderedProd a A = ∏ i ∈ A, a i := by
  rw [orderedProd_def, Finset.prod_eq_multiset_prod]
  exact Multiset.prod_map_sort (· ≤ ·) a A.val

/-- The ordered product over the empty set is `1`. -/
@[to_additive (attr := simp) /-- The ordered sum over the empty set is `0`. -/]
theorem orderedProd_empty (a : ι → M) : orderedProd a ∅ = 1 := by
  simp [orderedProd_def]

/-- The ordered product over a singleton is the value at its element. -/
@[to_additive (attr := simp) /-- The ordered sum over a singleton is the value at its element. -/]
theorem orderedProd_singleton (a : ι → M) (i : ι) : orderedProd a {i} = a i := by
  simp [orderedProd_def]

/-- Ordered products of families that agree on `A` are equal. -/
@[to_additive /-- Ordered sums of families that agree on `A` are equal. -/]
theorem orderedProd_congr {a b : ι → M} {A : Finset ι} (h : ∀ i ∈ A, a i = b i) :
    orderedProd a A = orderedProd b A := by
  simp only [orderedProd_def]
  rw [List.map_congr_left fun i hi ↦ h i ((mem_sort _).1 hi)]

/-- The ordered product of a constant family is a power. -/
@[to_additive (attr := simp) /-- The ordered sum of a constant family is a multiple. -/]
theorem orderedProd_const (x : M) (A : Finset ι) : orderedProd (fun _ ↦ x) A = x ^ #A := by
  simp [orderedProd_def]

/-- Monoid homomorphisms commute with ordered products. -/
@[to_additive (attr := simp) /-- Additive monoid homomorphisms commute with ordered sums. -/]
theorem map_orderedProd {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F) (a : ι → M)
    (A : Finset ι) : f (orderedProd a A) = orderedProd (fun i ↦ f (a i)) A := by
  simp [orderedProd_def, map_list_prod, Function.comp_def]

/-- Reindexing along an order embedding: the ordered product over the image of `A` is the ordered
product over `A` of the composed family. -/
@[to_additive (attr := simp) /-- Reindexing along an order embedding: the ordered sum over the image
of `A` is the ordered sum over `A` of the composed family. -/]
theorem orderedProd_map (a : ι → M) (f : κ ↪o ι) (A : Finset κ) :
    orderedProd a (A.map f.toEmbedding) = orderedProd (fun k ↦ a (f k)) A := by
  have hsort : A.sort.map f = (A.map f.toEmbedding).sort :=
    (f.strictMono.strictMonoOn _).map_finsetSort
  simp [orderedProd_def, ← hsort, Function.comp_def]

/-- If every element of `A` is less than every element of `B`, then the ordered product over
`A ∪ B` is the product of the ordered products over `A` and over `B`. -/
@[to_additive /-- If every element of `A` is less than every element of `B`, then the ordered sum
over `A ∪ B` is the sum of the ordered sums over `A` and over `B`. -/]
theorem orderedProd_union (a : ι → M) {A B : Finset ι} (h : ∀ i ∈ A, ∀ j ∈ B, i < j) :
    orderedProd a (A ∪ B) = orderedProd a A * orderedProd a B := by
  have hdisj : Disjoint A B := disjoint_left.2 fun i hA hB ↦ (h i hA i hB).false
  have hsort : (A ∪ B).sort = A.sort ++ B.sort := by
    rw [← disjUnion_eq_union A B hdisj]
    exact Multiset.sort_add (· ≤ ·) fun i hi j hj ↦ (h i hi j hj).le
  simp [orderedProd_def, hsort]

/-- If every element of `A` is less than `k`, then the ordered product over `insert k A` is the
ordered product over `A` times the value at `k`. -/
@[to_additive /-- If every element of `A` is less than `k`, then the ordered sum over `insert k A`
is the ordered sum over `A` plus the value at `k`. -/]
theorem orderedProd_insert_of_forall_lt (a : ι → M) {k : ι} {A : Finset ι} (h : ∀ i ∈ A, i < k) :
    orderedProd a (insert k A) = orderedProd a A * a k := by
  rw [← union_singleton, orderedProd_union, orderedProd_singleton]
  simpa using h

/-- If every element of `A` is greater than `k`, then the ordered product over `insert k A` is the
value at `k` times the ordered product over `A`. -/
@[to_additive /-- If every element of `A` is greater than `k`, then the ordered sum over
`insert k A` is the value at `k` plus the ordered sum over `A`. -/]
theorem orderedProd_insert_of_forall_gt (a : ι → M) {k : ι} {A : Finset ι} (h : ∀ i ∈ A, k < i) :
    orderedProd a (insert k A) = a k * orderedProd a A := by
  rw [insert_eq, orderedProd_union, orderedProd_singleton]
  simpa using h

/-- The ordered product over a union of ordered blocks `D j`, `j ∈ J`, is the ordered product over
`J` of the products of the blocks. -/
@[to_additive /-- The ordered sum over a union of ordered blocks `D j`, `j ∈ J`, is the ordered sum
over `J` of the sums of the blocks. -/]
theorem orderedProd_biUnion (a : ι → M) {D : κ → Finset ι} (J : Finset κ)
    (hD : ∀ i ∈ J, ∀ j ∈ J, i < j → ∀ x ∈ D i, ∀ y ∈ D j, x < y) :
    orderedProd a (J.biUnion D) = orderedProd (fun j ↦ orderedProd a (D j)) J := by
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert k J hk ih =>
    rw [orderedProd_insert_of_forall_lt _ hk, biUnion_insert, union_comm,
      ← ih fun i hi j hj ↦ hD i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)]
    refine orderedProd_union a fun x hx y hy ↦ ?_
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    exact hD i (mem_insert_of_mem hi) k (mem_insert_self k J) (hk i hi) x hx y hy

/-- An element commuting with `a i` for every `i ∈ A` commutes with the ordered product over `A`. -/
@[to_additive /-- An element commuting with `a i` for every `i ∈ A` commutes with the ordered sum
over `A`. -/]
theorem commute_orderedProd {a : ι → M} {A : Finset ι} {c : M} (h : ∀ i ∈ A, Commute c (a i)) :
    Commute c (orderedProd a A) := by
  rw [orderedProd_def]
  exact Commute.list_prod_right _ _ (by simpa using h)

/-- In the free monoid, the ordered product of the letters `i ∈ A` is the word listing `A` in
increasing order. -/
@[to_additive (attr := simp) /-- In the free additive monoid, the ordered sum of the letters
`i ∈ A` is the word listing `A` in increasing order. -/]
theorem orderedProd_freeMonoid_of (A : Finset ι) :
    orderedProd FreeMonoid.of A = FreeMonoid.ofList A.sort := by
  rw [orderedProd_def, ← FreeMonoid.lift_ofList]
  simpa only [MonoidHom.coe_id, Function.id_comp, id_eq] using
    DFunLike.congr_fun (FreeMonoid.lift_restrict (MonoidHom.id (FreeMonoid ι)))
      (FreeMonoid.ofList A.sort)

/-! ### Products along intervals of natural numbers -/

section Nat

/-- The ordered product over `range n` is the product `p 0 * p 1 * ⋯ * p (n - 1)` along
`List.range n`. -/
@[to_additive /-- The ordered sum over `range n` is the sum `p 0 + p 1 + ⋯ + p (n - 1)` along
`List.range n`. -/]
theorem orderedProd_range (p : ℕ → M) (n : ℕ) :
    orderedProd p (range n) = ((List.range n).map p).prod := by
  rw [orderedProd_def, sort_range]

/-- The first factor of the ordered product over `Ico k m`. -/
@[to_additive /-- The first summand of the ordered sum over `Ico k m`. -/]
theorem orderedProd_Ico_of_lt (p : ℕ → M) {k m : ℕ} (hk : k < m) :
    orderedProd p (Ico k m) = p k * orderedProd p (Ico (k + 1) m) := by
  have h : ∀ i ∈ Ico (k + 1) m, k < i := fun i hi ↦ (mem_Ico.1 hi).1
  rw [← insert_Ico_add_one_left_eq_Ico hk, orderedProd_insert_of_forall_gt p h]

/-- The descending product `p (t - 1) * ⋯ * p 1 * p 0`. -/
@[to_additive /-- The descending sum `p (t - 1) + ⋯ + p 1 + p 0`. -/]
def descendingProd (p : ℕ → M) (t : ℕ) : M := ((List.range t).reverse.map p).prod

/-- The descending product is the product along the reversed list `List.range t`. -/
@[to_additive /-- The descending sum is the sum along the reversed list `List.range t`. -/]
theorem descendingProd_def (p : ℕ → M) (t : ℕ) :
    descendingProd p t = ((List.range t).reverse.map p).prod := by
  rfl

/-- The descending product with no factors is `1`. -/
@[to_additive (attr := simp) /-- The descending sum with no summands is `0`. -/]
theorem descendingProd_zero (p : ℕ → M) : descendingProd p 0 = 1 := by
  simp [descendingProd_def]

/-- The first factor of a descending product. -/
@[to_additive /-- The first summand of a descending sum. -/]
theorem descendingProd_succ (p : ℕ → M) (t : ℕ) :
    descendingProd p (t + 1) = p t * descendingProd p t := by
  simp [descendingProd_def, List.range_succ]

/-- The descending product is the ordered product of the reflected sequence. -/
@[to_additive /-- The descending sum is the ordered sum of the reflected sequence. -/]
theorem descendingProd_eq_orderedProd (p : ℕ → M) (t : ℕ) :
    descendingProd p t = orderedProd (fun s ↦ p (t - 1 - s)) (range t) := by
  simp [descendingProd_def, orderedProd_range, List.range_eq_range', List.reverse_range',
    Function.comp_def]

/-- The ordered product over an interval is the descending product of the reflected sequence. -/
@[to_additive /-- The ordered sum over an interval is the descending sum of the reflected
sequence. -/]
theorem orderedProd_Ico_eq_descendingProd (p : ℕ → M) (k m : ℕ) :
    orderedProd p (Ico k m) = descendingProd (fun s ↦ p (m - 1 - s)) (m - k) := by
  induction h : m - k generalizing k with
  | zero => simp [Ico_eq_empty_of_le (Nat.sub_eq_zero_iff_le.1 h)]
  | succ t ih =>
    rw [orderedProd_Ico_of_lt p (by omega), ih (k + 1) (by omega), descendingProd_succ,
      show m - 1 - t = k by omega]

/-- Descending products of sequences that agree below `t` are equal. -/
@[to_additive /-- Descending sums of sequences that agree below `t` are equal. -/]
theorem descendingProd_congr {p q : ℕ → M} {t : ℕ} (h : ∀ s < t, p s = q s) :
    descendingProd p t = descendingProd q t :=
  congrArg List.prod (List.map_congr_left <| by simpa using h)

/-- Monoid homomorphisms commute with descending products. -/
@[to_additive (attr := simp) /-- Additive monoid homomorphisms commute with descending sums. -/]
theorem map_descendingProd {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F) (p : ℕ → M)
    (t : ℕ) : f (descendingProd p t) = descendingProd (fun s ↦ f (p s)) t := by
  simp [descendingProd_eq_orderedProd]

/-- An element commuting with `p 0, …, p (t - 1)` commutes with their descending product. -/
@[to_additive /-- An element commuting with `p 0, …, p (t - 1)` commutes with their descending
sum. -/]
theorem commute_descendingProd {p : ℕ → M} {t : ℕ} {c : M} (h : ∀ s < t, Commute c (p s)) :
    Commute c (descendingProd p t) := by
  rw [descendingProd_eq_orderedProd]
  exact commute_orderedProd fun s hs ↦ h _ (by have := mem_range.1 hs; omega)

end Nat

end TauCeti
