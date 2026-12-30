/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Pairs
import Mathlib.Tactic.Abel

/-!
# Permuting the indices in sums and products over increasing pairs

For a finite linear order `ι`, this file treats products and sums over the finite set of pairs
`p : ι × ι` with `p.1 < p.2`. If the function is symmetric they do not change when the indices are
permuted. If it is a difference `a p.1 - a p.2`, permuting the indices changes the sum by twice an
explicit element. For `a : Fin n → ℤ` the sum is the pairing of the cocharacter `a` of `GL_n` with
the sum of the positive roots, so this pairing changes by an even integer.

## Main results

* `TauCeti.prod_filter_lt_comp_perm`, `TauCeti.sum_filter_lt_comp_perm`: the invariance for a
  symmetric function.
* `TauCeti.sum_filter_lt_sub_comp_perm_sub`: the difference for `a p.1 - a p.2` is
  `2 • ∑ (a (σ p.1) - a p.1)`.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **A product over the increasing pairs of a symmetric function is permutation invariant.** This
is `TauCeti.prod_prod_Ioi_comp_perm` for the product over the finite set of increasing pairs. -/
@[to_additive /-- **A sum over the increasing pairs of a symmetric function is permutation
invariant.** This is `TauCeti.sum_sum_Ioi_comp_perm` for the sum over the finite set of increasing
pairs. -/]
theorem prod_filter_lt_comp_perm {M : Type*} [CommMonoid M] (f : ι → ι → M) (σ : Equiv.Perm ι)
    (hf : ∀ i j, f i j = f j i) :
    ∏ p : ι × ι with p.1 < p.2, f (σ p.1) (σ p.2) = ∏ p : ι × ι with p.1 < p.2, f p.1 p.2 := by
  let _ : LocallyFiniteOrderTop ι :=
    .ofIci ι (fun a ↦ univ.filter (a ≤ ·)) fun _ _ ↦ by simp
  have hpairs (F : ι → ι → M) :
      ∏ p : ι × ι with p.1 < p.2, F p.1 p.2 = ∏ i, ∏ j ∈ Ioi i, F i j :=
    prod_finset_product' _ _ _ fun p ↦ by simp
  rw [hpairs fun i j ↦ f (σ i) (σ j), hpairs, prod_prod_Ioi_comp_perm f σ hf]

/-- **Parity of the change under a permutation.** Permuting the indices changes the sum of
`a i - a j` over the pairs `i < j` by twice the sum of `a (σ i) - a i` over these pairs. -/
theorem sum_filter_lt_sub_comp_perm_sub {M : Type*} [AddCommGroup M] (a : ι → M)
    (σ : Equiv.Perm ι) :
    ∑ p : ι × ι with p.1 < p.2, (a (σ p.1) - a (σ p.2)) -
        ∑ p : ι × ι with p.1 < p.2, (a p.1 - a p.2) =
      2 • ∑ p : ι × ι with p.1 < p.2, (a (σ p.1) - a p.1) := by
  have h := sum_filter_lt_comp_perm (fun i j ↦ a i + a j) σ fun i j ↦ add_comm _ _
  rw [← sub_eq_zero, ← sum_sub_distrib] at h
  rw [← sub_eq_zero, ← neg_eq_zero, ← h, ← sum_sub_distrib, ← sum_nsmul, ← sum_sub_distrib,
    ← sum_neg_distrib]
  exact sum_congr rfl fun p _ ↦ by abel

end TauCeti
