/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.Enumerative.StarsAndBars
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Infinite sums over words

Rearrangements of infinite sums over words, used to pass between weighted and unweighted counts.
A sum over the lists of natural numbers with a given length and a given sum is a sum over functions
on `Fin n`. A sum of product weights over words depends only on the number of words with each
multiset of letters, since the product weight does not depend on the order of the letters. The sum
of the product weights of all words of length `k` is the `k`-th power of the total weight of the
letters, so a sum over all words is a power series in this total weight.

## Main statements

* `TauCeti.tsum_list_length_sum_eq_tsum_fin`: lists of length `n` with prescribed sum, as functions
  on `Fin n`.
* `TauCeti.tsum_prod_map_eq_tsum_natCard_mul`: a sum of product weights, grouped by the multiset of
  letters.
* `TauCeti.tsum_length_mul_prod_map`: a sum of product weights over all words, with a factor
  depending on the length, as a power series.
-/

public section

open scoped ENNReal

namespace TauCeti

/-- A sum over the lists `x` of natural numbers of length `n` with `x.sum + r = k` is the sum over
the functions `x : Fin n → ℕ` with `(∑ i, x i) + r = k`. For `k < r` both sums are empty. -/
theorem tsum_list_length_sum_eq_tsum_fin {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (F : List ℕ → M) (n r k : ℕ) :
    (∑' x : {x : List ℕ // x.length = n ∧ x.sum + r = k}, F x.val) =
      ∑' x : {x : Fin n → ℕ // (∑ i, x i) + r = k}, F (List.ofFn x.val) := by
  rcases le_or_gt r k with h | h
  · let e : {x : Fin n → ℕ // (∑ i, x i) + r = k} ≃ {x : List ℕ // x.length = n ∧ x.sum + r = k} :=
      (Equiv.subtypeEquivRight fun _ ↦ (eq_tsub_iff_add_eq_of_le h).symm).trans <|
        (List.lengthSumEquivFinSum n (k - r)).symm.trans <|
          Equiv.subtypeEquivRight fun _ ↦ and_congr_right' (eq_tsub_iff_add_eq_of_le h)
    have he (x) : (e x).val = List.ofFn x.val := by
      simp [e]
    simpa only [he] using (e.tsum_eq fun x ↦ F x.val).symm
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

/-- The sum over all words of a factor `w k` depending on the length `k` times the product weight of
the word is the power series with coefficients `w k` at the total weight of the letters. -/
theorem tsum_length_mul_prod_map {α : Type*} (w : ℕ → ℝ≥0∞) (f : α → ℝ≥0∞) :
    ∑' l : List α, w l.length * (l.map f).prod = ∑' k, w k * (∑' a, f a) ^ k := by
  rw [← List.equivSigmaTuple.symm.tsum_eq, tsum_sigma']
  refine tsum_congr fun k ↦ ?_
  simp only [List.equivSigmaTuple_symm_apply, List.length_ofFn, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply]
  rw [ENNReal.tsum_mul_left, ← ENNReal.prod_tsum, Fin.prod_const]

end TauCeti
