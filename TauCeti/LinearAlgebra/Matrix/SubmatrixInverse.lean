/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.BigOperators

/-!
# Inverting a principal block against its rows

Let `Q` be a square matrix over a commutative ring and `A` a finite set of indices whose
principal block `Q_{AA}` is invertible. Splitting the rows `Q_{A,·}` of `Q` into the columns in
`A` and the columns outside `A`, the vector `Q_{AA}⁻¹ (Q v)_A` is `v_A` plus
`Q_{AA}⁻¹ Q_{A,-A} v_{-A}`. This is the block-inverse identity behind conditioning a Gaussian
vector through its precision matrix.

## Main results

* `Matrix.inv_submatrix_mulVec_submatrix_mulVec_apply`: the entries of `Q_{AA}⁻¹ (Q v)_A`.

The statement is adapted from `MSSS/Lattice/GaussianMarkov.lean` of
<https://github.com/bjbraams/lean-MSSS>, with blocks indexed by finite sets.
-/

public section

open Finset
open scoped Matrix

namespace Matrix

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [CommRing α]

/-- **Entries of the precision residual.** If the principal block `Q_{AA}` is invertible, the
`a`-th entry of `Q_{AA}⁻¹ (Q v)_A` is `v_a + ∑_{j ∉ A} (Q_{AA}⁻¹ Q_{A,-A})_{aj} v_j`. -/
theorem inv_submatrix_mulVec_submatrix_mulVec_apply {Q : Matrix ι ι α} {A : Finset ι}
    (hQ : IsUnit (Q.submatrix ((↑) : A → ι) ((↑) : A → ι)).det) (v : ι → α) (a : A) :
    ((Q.submatrix ((↑) : A → ι) ((↑) : A → ι))⁻¹ *ᵥ (Q.submatrix ((↑) : A → ι) id *ᵥ v)) a =
      v a + ∑ j : ↥(univ \ A),
        ((Q.submatrix ((↑) : A → ι) ((↑) : A → ι))⁻¹ *
          Q.submatrix ((↑) : A → ι) ((↑) : ↥(univ \ A) → ι)) a j * v j := by
  have hsplit : Q.submatrix ((↑) : A → ι) id *ᵥ v =
      Q.submatrix ((↑) : A → ι) ((↑) : A → ι) *ᵥ (fun j : A ↦ v j) +
        Q.submatrix ((↑) : A → ι) ((↑) : ↥(univ \ A) → ι) *ᵥ (fun j : ↥(univ \ A) ↦ v j) := by
    funext b
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.add_apply]
    rw [Finset.sum_coe_sort A (fun j ↦ Q b j * v j),
      Finset.sum_coe_sort (univ \ A) (fun j ↦ Q b j * v j), add_comm,
      Finset.sum_sdiff (subset_univ A)]
  rw [hsplit, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec, mulVec_mulVec,
    Pi.add_apply, mulVec, dotProduct]

end Matrix
