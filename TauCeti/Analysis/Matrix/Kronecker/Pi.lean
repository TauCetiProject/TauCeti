/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

/-!
# Entrywise norm bounds for finite Kronecker products

An entry of `Matrix.kroneckerPi A` is a product of entries of the factors, so its norm is at most
the product of their norms. Choose for every factor `s` a finite family of matrices `z s x`. The
choice functions `f` index the Kronecker products of the `z s (f s)`, and expanding a product of
sums bounds the entries of a sum of such products, over any set of choice functions, by the
product over `s` of the sums over `x` of the norms of the entries of `z s x`.

## Main results

* `Matrix.norm_kroneckerPi_apply_le`: the bound for one Kronecker product.
* `Matrix.norm_sum_kroneckerPi_apply_le`: the bound for a sum of Kronecker products.
-/

public section

namespace Matrix

variable {R S : Type*} [SeminormedCommRing R] [NormOneClass R] [Fintype S] {a b : S → Type*}

/-- The norm of an entry of a finite Kronecker product is at most the product of the norms of the
corresponding entries of the factors. -/
theorem norm_kroneckerPi_apply_le (A : ∀ s, Matrix (a s) (b s) R) (i : ∀ s, a s) (j : ∀ s, b s) :
    ‖kroneckerPi A i j‖ ≤ ∏ s, ‖A s (i s) (j s)‖ := by
  rw [kroneckerPi_apply]
  exact Finset.norm_prod_le _ _

/-- The norm of an entry of a sum of Kronecker products of matrices `z s (f s)`, over any set of
choice functions `f`, is at most the product over the factors `s` of the sums over `x` of the
norms of the corresponding entries of `z s x`. -/
theorem norm_sum_kroneckerPi_apply_le {Λ : S → Type*} [∀ s, Fintype (Λ s)]
    (z : ∀ s, Λ s → Matrix (a s) (b s) R) (F : Finset (∀ s, Λ s)) (i : ∀ s, a s) (j : ∀ s, b s) :
    ‖(∑ f ∈ F, kroneckerPi fun s ↦ z s (f s)) i j‖ ≤ ∏ s, ∑ x, ‖z s x (i s) (j s)‖ := by
  classical
  rw [Matrix.sum_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact (norm_sum_le_of_le F fun f _ ↦ norm_kroneckerPi_apply_le _ i j).trans
    (Finset.sum_le_sum_of_subset_of_nonneg F.subset_univ fun _ _ _ ↦ by positivity)

end Matrix
