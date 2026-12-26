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

Summing `(∏ k, w k (j k)) • ∏ k ∈ B, f k (j k)` over all dependent functions `j : ∀ k, ι k`
factors one coordinate at a time: each `k ∈ B` contributes `∑ i, w k i • f k i` and every other
coordinate contributes `∑ i, w k i` (`Fintype.sum_prod_smul_prod`). With weights of total mass one
this is the expectation of a product of independent draws, the `k`-th from the law `w k`, and only
the draws indexed by `B` matter. Taking identical coordinates, `B = univ` and weights in `R` itself
recovers `Fintype.sum_pow`.
-/

public section

open Finset

namespace Fintype

/-- Summing a product of weighted draws over all dependent functions `j : ∀ k, ι k` factors
coordinatewise: each coordinate `k ∈ B` contributes `∑ i, w k i • f k i` and every other coordinate
contributes `∑ i, w k i`. -/
theorem sum_prod_smul_prod {κ S R : Type*} {ι : κ → Type*} [Fintype κ] [DecidableEq κ]
    [∀ k, Fintype (ι k)] [CommSemiring S] [CommSemiring R] [Algebra S R] (w : ∀ k, ι k → S)
    (f : ∀ k, ι k → R) (B : Finset κ) :
    ∑ j : ∀ k, ι k, (∏ k, w k (j k)) • ∏ k ∈ B, f k (j k) =
      (∏ k ∈ Bᶜ, ∑ i, w k i) • ∏ k ∈ B, ∑ i, w k i • f k i := by
  have h1 (j : ∀ k, ι k) : (∏ k, w k (j k)) • ∏ k ∈ B, f k (j k) =
      ∏ k, w k (j k) • (if k ∈ B then f k (j k) else 1) := by
    rw [prod_smul, prod_ite_mem]
  have h2 (k : κ) : ∑ i, w k i • (if k ∈ B then f k i else 1) =
      if k ∈ B then ∑ i, w k i • f k i else (∑ i, w k i) • 1 := by
    split_ifs
    · rfl
    · rw [Finset.sum_smul]
  simp_rw [h1]
  rw [← prod_sum fun k i ↦ w k i • (if k ∈ B then f k i else 1)]
  simp_rw [h2]
  rw [prod_ite]
  simp [filter_notMem_eq_sdiff, compl_eq_univ_sdiff, prod_smul, mul_comm]

end Fintype
