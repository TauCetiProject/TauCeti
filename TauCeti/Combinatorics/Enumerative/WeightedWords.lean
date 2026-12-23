/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Data.Fintype.List
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Enumerative.StarsAndBars

/-!
# Infinite sums over words

Two rearrangements of infinite sums over words, used to pass between weighted and unweighted counts.
A sum over the lists of natural numbers with a given length and a given sum is a sum over functions
on `Fin n`. A sum of product weights over words depends only on the number of words with each
multiset of letters, since the product weight does not depend on the order of the letters.

## Main statements

* `TauCeti.tsum_list_length_sum_eq_tsum_fin`: lists of length `n` with prescribed sum, as functions
  on `Fin n`.
* `Function.Injective.finite_coe_multiset_eq`: an injective family of words has finitely many words
  with a given multiset of letters.
* `TauCeti.tsum_prod_map_eq_tsum_natCard_mul`: a sum of product weights, grouped by the multiset of
  letters.
-/

public section

open scoped ENNReal

/-- For an injective family `g` of words, only finitely many `g b` have a given multiset `M` of
letters, since `M` has finitely many orderings. -/
theorem Function.Injective.finite_coe_multiset_eq {α β : Type*} {g : β → List α}
    (hg : Function.Injective g) (M : Multiset α) : Finite {b // (g b : Multiset α) = M} :=
  Set.Finite.to_subtype (s := {b | (g b : Multiset α) = M}) <|
    (M.lists.finite_toSet.preimage hg.injOn).subset fun b hb ↦
      (Multiset.mem_lists_iff M (g b)).2 (Eq.symm hb)

namespace TauCeti

/-- A sum over the lists `x` of natural numbers of length `n` with `x.sum + r = k` is the sum over
the functions `x : Fin n → ℕ` with `(∑ i, x i) + r = k`. For `k < r` both sums are empty. -/
theorem tsum_list_length_sum_eq_tsum_fin {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (F : List ℕ → M) (n r k : ℕ) :
    (∑' x : {x : List ℕ // x.length = n ∧ x.sum + r = k}, F x.val) =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + r = k}, F (List.ofFn x.val) := by
  rcases le_or_gt r k with h | h
  · have hsum (a : ℕ) : (a + r = k) = (a = k - r) := propext (eq_tsub_iff_add_eq_of_le h).symm
    rw [funext fun x : List ℕ ↦ congrArg (x.length = n ∧ ·) (hsum x.sum),
      funext fun x : Fin n → ℕ ↦ hsum (∑ i, x i)]
    simpa only [List.lengthSumEquivFinSum_symm_apply] using
      ((List.lengthSumEquivFinSum n (k - r)).symm.tsum_eq fun x ↦ F x.val).symm
  · have : IsEmpty {x : List ℕ // x.length = n ∧ x.sum + r = k} := ⟨fun x ↦ by grind⟩
    have : IsEmpty {x : Fin n → ℕ // (∑ i, x i) + r = k} := ⟨fun x ↦ by grind⟩
    rw [tsum_empty, tsum_empty]

/-- Let `g b` be a word for each `b : β`, such that every multiset of letters comes from finitely
many `b`. The sum of the product weights of these words, grouped by the multiset `M` of letters, is
the sum over `M` of the number of `b` for which `g b` has letters `M` times the product weight of
`M`.
For an injective `g` the finiteness is `Function.Injective.finite_coe_multiset_eq`. -/
theorem tsum_prod_map_eq_tsum_natCard_mul {α β : Type*} (w : α → ℝ≥0∞) {g : β → List α}
    (hg : ∀ M : Multiset α, Finite {b // (g b : Multiset α) = M}) :
    ∑' b, ((g b).map w).prod =
      ∑' M : Multiset α, Nat.card {b // (g b : Multiset α) = M} * (M.map w).prod := by
  rw [← tsum_fiberwise _ fun b ↦ (g b : Multiset α)]
  refine tsum_congr fun M ↦ ?_
  have hword (b : (fun b ↦ (g b : Multiset α)) ⁻¹' {M}) :
      ((g b.val).map w).prod = (M.map w).prod := by
    have hb : (g b.val : Multiset α) = M := Set.mem_singleton_iff.1 (Set.mem_preimage.1 b.property)
    simpa using congrArg (fun N : Multiset α ↦ (N.map w).prod) hb
  have := hg M
  have hcard : ENat.card ((fun b ↦ (g b : Multiset α)) ⁻¹' {M}) =
      ENat.card {b // (g b : Multiset α) = M} :=
    ENat.card_congr (Equiv.subtypeEquivRight fun b ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff])
  rw [tsum_congr hword, ENNReal.tsum_const, hcard, ← ENat.toENNReal_coe,
    ← ENat.card_eq_coe_natCard]

end TauCeti
