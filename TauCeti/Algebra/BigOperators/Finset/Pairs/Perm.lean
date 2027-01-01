/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Pairs
import Mathlib.Tactic.Abel

/-!
# Reindexing sums and products over increasing pairs

For a finite linear order `ι`, this file treats products and sums over the finite set of pairs
`p : ι × ι` with `p.1 < p.2`. If the function is symmetric they do not change when the indices are
permuted, or reindexed by another finite linear order. If it is a difference `a p.1 - a p.2`,
permuting the indices changes the sum by twice an explicit element. For `a : Fin n → ℤ` the sum is
the pairing of the cocharacter `a` of `GL_n` with the sum of the positive roots, so this pairing
changes by an even integer.

## Main results

* `TauCeti.prod_filter_lt_comp_equiv`, `TauCeti.sum_filter_lt_comp_equiv`: the invariance for a
  symmetric function, under any equivalence of index types.
* `TauCeti.prod_filter_lt_comp_of_strictAnti`, `TauCeti.sum_filter_lt_comp_of_strictAnti`: a
  strictly decreasing equivalence exchanges the entries of the pairs.
* `TauCeti.sum_filter_lt_sub_comp_perm_sub`: the difference for `a p.1 - a p.2` is
  `2 • ∑ (a (σ p.1) - a p.1)`.
* `TauCeti.sum_filter_lt_add_smul_single_sub_single`: the change of the sum of `a p.1` when a
  multiple of `e_j - e_i` is added to `a`, for `i ⋖ j`.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **A product over the increasing pairs of a symmetric function is invariant under reindexing.**
This is `TauCeti.prod_increasingPairs_comp_equiv` for the product over the finite set of increasing
pairs. -/
@[to_additive /-- **A sum over the increasing pairs of a symmetric function is invariant under
reindexing.** This is `TauCeti.sum_increasingPairs_comp_equiv` for the sum over the finite set of
increasing pairs. -/]
theorem prod_filter_lt_comp_equiv {κ M : Type*} [Fintype κ] [LinearOrder κ] [CommMonoid M]
    (f : κ → κ → M) (e : ι ≃ κ) (hf : ∀ i j, f i j = f j i) :
    ∏ p : ι × ι with p.1 < p.2, f (e p.1) (e p.2) = ∏ p : κ × κ with p.1 < p.2, f p.1 p.2 := by
  rw [prod_subtype (p := fun p : ι × ι ↦ p.1 < p.2) _ (by simp),
    prod_subtype (p := fun p : κ × κ ↦ p.1 < p.2) _ (by simp)]
  exact prod_increasingPairs_comp_equiv f e hf

/-- Reindexing a product over increasing pairs by a strictly decreasing equivalence exchanges the
two entries of each pair. -/
@[to_additive /-- Reindexing a sum over increasing pairs by a strictly decreasing equivalence
exchanges the two entries of each pair. -/]
theorem prod_filter_lt_comp_of_strictAnti {κ M : Type*} [Fintype κ] [LinearOrder κ] [CommMonoid M]
    (f : κ → κ → M) {e : ι ≃ κ} (he : StrictAnti e) :
    ∏ p : ι × ι with p.1 < p.2, f (e p.1) (e p.2) = ∏ p : κ × κ with p.1 < p.2, f p.2 p.1 :=
  prod_equiv ((Equiv.prodComm _ _).trans (e.prodCongr e)) (by simp [he.lt_iff_gt]) (by simp)

/-- **Parity of the change under a permutation.** Permuting the indices changes the sum of
`a i - a j` over the pairs `i < j` by twice the sum of `a (σ i) - a i` over these pairs. -/
theorem sum_filter_lt_sub_comp_perm_sub {M : Type*} [AddCommGroup M] (a : ι → M)
    (σ : Equiv.Perm ι) :
    ∑ p : ι × ι with p.1 < p.2, (a (σ p.1) - a (σ p.2)) -
        ∑ p : ι × ι with p.1 < p.2, (a p.1 - a p.2) =
      2 • ∑ p : ι × ι with p.1 < p.2, (a (σ p.1) - a p.1) := by
  have h := sum_filter_lt_comp_equiv (fun i j ↦ a i + a j) σ fun i j ↦ add_comm _ _
  simp only [sum_add_distrib, sum_sub_distrib, two_nsmul] at h ⊢
  rw [← eq_sub_iff_add_eq] at h
  rw [h]
  abel

/-- For a covering pair `i ⋖ j`, adding `k (e_j - e_i)` to `a` lowers the sum of `a p.1` over the
pairs `p.1 < p.2` by `k`, since there is one more index above `i` than above `j`. -/
theorem sum_filter_lt_add_smul_single_sub_single {A : Type*} [Ring A] {i j : ι} (hij : i ⋖ j)
    (a : ι → A) (k : A) :
    ∑ p : ι × ι with p.1 < p.2, (a + k • (Pi.single j 1 - Pi.single i 1) : ι → A) p.1 =
      (∑ p : ι × ι with p.1 < p.2, a p.1) - k := by
  classical
  have h (l : ι) : ∑ p : ι × ι with p.1 < p.2, (Pi.single l 1 : ι → A) p.1 =
      (#{x | l < x} : A) := by
    rw [sum_finset_product' _ univ (fun a ↦ {x | a < x}) (by simp)
      (f := fun a _ ↦ (Pi.single l 1 : ι → A) a)]
    simp [Pi.single_apply]
  have hcard : #{x | i < x} = #{x | j < x} + 1 := by
    rw [← card_insert_of_notMem (a := j) (by simp)]
    congr 1
    ext x
    have h₁ := hij.1
    have h₂ := hij.2 (c := x)
    simp only [mem_filter_univ, mem_insert]
    grind
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, h, hcard]
  rw [Nat.cast_add, Nat.cast_one, sub_add_cancel_left, mul_neg_one, sub_eq_add_neg]

end TauCeti
