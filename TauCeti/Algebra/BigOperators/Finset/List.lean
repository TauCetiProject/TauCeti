/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sums over finite sets of words

A sum over a finite set of nonempty words splits according to the first letter of the words.

Let `S` be a finite set of words that contains every proper prefix of a word `v` and no word that
extends `v`. Then the members of `S` that are prefixes of `v` are its proper prefixes `v.take i`,
`i < v.length`, and a sum or product over `S` splits into the one over these prefixes and the one
over the other members of `S`. When words are the addresses of the vertices of a tree, this
separates the strict ancestors of the vertex `v` from the other vertices.

## Main results

* `TauCeti.sum_eq_sum_sum_preimage_cons`: a sum over a finite set `P` of nonempty words is the
  sum, over each letter `i`, of the sum over the words `v` with `i :: v ∈ P`.
* `List.prod_range_take_mul_prod_filter_not_prefix`: a product over `S` is the product over the
  proper prefixes of `v` times the product over the members of `S` that are not prefixes of `v`.
-/

public section

open Finset

namespace TauCeti

variable {ι M : Type*}

/-- A sum over a finite set of nonempty words splits according to the first letter of the words:
the words beginning with `i` are the words `i :: v` with `v` in the preimage of the set under
`List.cons i`. -/
theorem sum_eq_sum_sum_preimage_cons [Fintype ι] [AddCommMonoid M]
    {P : Finset (List ι)} (hnil : [] ∉ P) (g : List ι → M) :
    ∑ w ∈ P, g w = ∑ i, ∑ v ∈ P.preimage (List.cons i) List.cons_injective.injOn, g (i :: v) := by
  rw [← sum_sigma univ _ fun x : (_ : ι) × List ι ↦ g (x.1 :: x.2)]
  refine (sum_bij (fun x _ ↦ x.1 :: x.2) (fun x hx ↦ by simpa using hx) (fun x _ y _ h ↦ ?_)
    (fun w hw ↦ ?_) fun _ _ ↦ rfl).symm
  · simpa [Sigma.ext_iff] using h
  · obtain ⟨i, v, rfl⟩ := List.exists_cons_of_ne_nil (ne_of_mem_of_not_mem hw hnil)
    exact ⟨⟨i, v⟩, by simpa using hw, rfl⟩

end TauCeti

namespace List

/-- Let `S` be a finite set of lists that contains the proper prefixes `v.take i` of `v` and no list
extending `v`. A product over `S` is the product over the proper prefixes of `v` times the product
over the members of `S` that are not prefixes of `v`. -/
@[to_additive /-- Let `S` be a finite set of lists that contains the proper prefixes `v.take i` of
`v` and no list extending `v`. A sum over `S` is the sum over the proper prefixes of `v` plus the
sum over the members of `S` that are not prefixes of `v`. -/]
theorem prod_range_take_mul_prod_filter_not_prefix {α M : Type*} [DecidableEq α] [CommMonoid M]
    (g : List α → M) {S : Finset (List α)} {v : List α} (hv : ∀ i < v.length, v.take i ∈ S)
    (hS : ∀ u ∈ S, ¬v <+: u) :
    (∏ i ∈ Finset.range v.length, g (v.take i)) * ∏ u ∈ S with ¬u <+: v, g u = ∏ u ∈ S, g u := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (· <+: v) g]
  congr 1
  refine Finset.prod_nbij' (fun i ↦ v.take i) length (fun i hi ↦ ?_) (fun u hu ↦ ?_)
    (fun i hi ↦ ?_) (fun u hu ↦ ?_) fun _ _ ↦ rfl
  · exact Finset.mem_filter.2 ⟨hv i (Finset.mem_range.1 hi), take_prefix i v⟩
  · obtain ⟨huS, huv⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_range.2 (huv.length_le.lt_of_ne fun h ↦
      hS u huS (huv.eq_of_length h ▸ prefix_rfl))
  · simp [(Finset.mem_range.1 hi).le]
  · exact (prefix_iff_eq_take.1 (Finset.mem_filter.1 hu).2).symm

end List
