/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finitely supported functions on a sigma type, block by block

A finitely supported function `l : (Σ k, ι k) →₀ M` is the sum of its blocks `l.split k`, each
carried back to the summand `k` by `Finsupp.embDomain (Function.Embedding.sigmaMk k)`, when there
are finitely many summands. Conversely, the block `k` of a sum of such carried blocks `a j` is
`a k`.

## Main results

* `Finsupp.split_sum_embDomain_sigmaMk`: the block `k` of `∑ j ∈ s, (a j).embDomain (sigmaMk j)`
  is `a k` for `k ∈ s`.
* `Finsupp.sum_embDomain_sigmaMk_split`: `∑ k, (l.split k).embDomain (sigmaMk k) = l`.
-/

public section

namespace Finsupp

variable {κ M : Type*} {ι : κ → Type*} [AddCommMonoid M]

/-- The block `k` of the sum over `j ∈ s` of the functions `a j`, each carried to the summand `j`
of the sigma type, is `a k` when `k ∈ s`. -/
theorem split_sum_embDomain_sigmaMk {s : Finset κ} (a : ∀ k, ι k →₀ M) {k : κ} (hk : k ∈ s) :
    (∑ j ∈ s, (a j).embDomain (Function.Embedding.sigmaMk j)).split k = a k := by
  classical
  ext x
  rw [split_apply, finsetSum_apply, Finset.sum_eq_single_of_mem k hk]
  · exact embDomain_apply_self (Function.Embedding.sigmaMk k) (a k) x
  · intro j _ hj
    refine embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨y, hy⟩
    exact hj (congrArg Sigma.fst hy)

/-- With finitely many summands, a finitely supported function on the sigma type is the sum of its
blocks, each carried back to its summand. -/
theorem sum_embDomain_sigmaMk_split [Fintype κ] (l : (Σ k, ι k) →₀ M) :
    ∑ k, (l.split k).embDomain (Function.Embedding.sigmaMk k) = l := by
  ext ⟨k, x⟩
  rw [← split_apply, split_sum_embDomain_sigmaMk (fun k ↦ l.split k) (Finset.mem_univ k),
    split_apply]

end Finsupp
