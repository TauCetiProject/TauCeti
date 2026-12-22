/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators

/-!
# Weighted sums of products over all functions

Summing `(∏ k, w (j k)) • ∏ k ∈ B, f (j k)` over all functions `j : κ → ι` factors one
coordinate at a time: each `k ∈ B` contributes `∑ i, w i • f i` and every other coordinate
contributes `∑ i, w i` (`Fintype.sum_prod_smul_prod`). With weights of total mass one this is the
expectation of a product of independent draws from the law `w`, and only the draws indexed by
`B` matter. It generalizes `Fintype.sum_pow`, the case `B = univ` with weights in the algebra
itself.
-/

public section

open Finset

namespace Fintype

/-- Summing a product of weighted draws over all functions `j : κ → ι` factors coordinatewise:
the coordinates in `B` contribute `∑ i, w i • f i` and the others contribute `∑ i, w i`. -/
theorem sum_prod_smul_prod {κ ι S R : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [CommSemiring S] [CommSemiring R] [Algebra S R] (w : ι → S) (f : ι → R) (B : Finset κ) :
    ∑ j : κ → ι, (∏ k, w (j k)) • ∏ k ∈ B, f (j k) =
      (∑ i, w i) ^ #Bᶜ • (∑ i, w i • f i) ^ #B := by
  have h1 (j : κ → ι) : (∏ k, w (j k)) • ∏ k ∈ B, f (j k) =
      ∏ k, w (j k) • (if k ∈ B then f (j k) else 1) := by
    rw [prod_smul, prod_ite_mem]
  have h2 (k : κ) : ∑ i, w i • (if k ∈ B then f i else 1) =
      if k ∈ B then ∑ i, w i • f i else (∑ i, w i) • 1 := by
    split_ifs
    · rfl
    · rw [Finset.sum_smul]
  simp_rw [h1]
  rw [← prod_sum fun k i ↦ w i • (if k ∈ B then f i else 1)]
  simp_rw [h2]
  rw [prod_ite, prod_const, prod_const, smul_pow, one_pow, filter_mem_eq_inter, univ_inter,
    filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, mul_smul_one]

end Fintype
