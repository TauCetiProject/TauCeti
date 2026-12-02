/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finitely supported functions on a sigma type, block by block

Mathlib's `Finsupp.split` takes the block `k` of a finitely supported function
`l : (Σ k, ι k) →₀ M`, and `Finsupp.embSigma` carries a function on `ι k` into the summand `k`.
With finitely many summands, `l` is the sum of its blocks carried back to their summands.
Conversely, the block `k` of a sum of carried functions `embSigma (a j)` is `a k`.

## Main results

* `Finsupp.split_sum_embSigma`: the block `k` of `∑ j ∈ s, embSigma (a j)` is `a k` for `k ∈ s`.
* `Finsupp.sum_embSigma_split`: `∑ k, embSigma (l.split k) = l`.
-/

public section

namespace Finsupp

variable {κ M : Type*} {ι : κ → Type*} [AddCommMonoid M]

/-- The block `k` of the sum over `j ∈ s` of the functions `a j`, each carried to the summand `j`
of the sigma type, is `a k` when `k ∈ s`. -/
theorem split_sum_embSigma {s : Finset κ} (a : ∀ k, ι k →₀ M) {k : κ} (hk : k ∈ s) :
    (∑ j ∈ s, embSigma (a j)).split k = a k := by
  ext x
  rw [split_apply, finsetSum_apply, Finset.sum_eq_single_of_mem k hk
    fun j _ hj ↦ embSigma_apply_of_ne (a j) hj.symm x, embSigma_apply_self]

/-- With finitely many summands, a finitely supported function on the sigma type is the sum of its
blocks, each carried back to its summand. -/
@[simp]
theorem sum_embSigma_split [Fintype κ] (l : (Σ k, ι k) →₀ M) : ∑ k, embSigma (l.split k) = l := by
  ext ⟨k, x⟩
  rw [← split_apply, split_sum_embSigma (fun k ↦ l.split k) (Finset.mem_univ k), split_apply]

end Finsupp
