/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators

/-!
# Inverses of principal blocks

Let `Q` be a square matrix over a commutative ring and `A` a finite set of indices whose
principal block `Q_{AA}` is invertible. Splitting the rows `Q_{A,·}` of `Q` into the columns in
`A` and the columns outside `A`, the vector `Q_{AA}⁻¹ (Q v)_A` is `v_A` plus
`Q_{AA}⁻¹ Q_{A,-A} v_{-A}`. This is the block-inverse identity behind conditioning a Gaussian
vector through its precision matrix.

This file also records the basic facts used along the way: selecting rows of `Q` and then
multiplying by `Q⁻¹` selects the same rows of the identity, principal blocks of a positive
definite matrix are invertible, and a principal block with a single index has as inverse the
inverse of its only entry.

## Main results

* `Matrix.inv_submatrix_mulVec_submatrix_mulVec_apply`: the entries of `Q_{AA}⁻¹ (Q v)_A`.
* `Matrix.submatrix_id_mul_nonsing_inv`: `Q_{e,·} Q⁻¹ = 1_{e,·}` for invertible `Q`.
* `Matrix.PosDef.isUnit_det_submatrix`: principal blocks of a positive definite matrix are
  invertible.
* `Matrix.inv_submatrix_apply_of_subsingleton`: the inverse of a principal block with a single
  index.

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

/-- Selecting the rows `e` of an invertible matrix `Q` and multiplying by `Q⁻¹` selects the rows
`e` of the identity matrix. -/
theorem submatrix_id_mul_nonsing_inv {m : Type*} {Q : Matrix ι ι α} (hQ : IsUnit Q.det)
    (e : m → ι) : Q.submatrix e id * Q⁻¹ = (1 : Matrix ι ι α).submatrix e id := by
  rw [← submatrix_id_id Q⁻¹, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    mul_nonsing_inv Q hQ]

omit [Fintype ι] [DecidableEq ι] in
/-- The principal block of a positive definite matrix along an injective map is invertible. -/
theorem PosDef.isUnit_det_submatrix {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    [PartialOrder K] [StarRing K] {M : Matrix ι ι K} (hM : M.PosDef) {e : m → ι}
    (he : Function.Injective e) : IsUnit (M.submatrix e e).det :=
  (isUnit_iff_isUnit_det _).mp (hM.submatrix he).isUnit

omit [Fintype ι] [DecidableEq ι] in
/-- A principal block with a single index has as inverse the inverse of its only entry. -/
theorem inv_submatrix_apply_of_subsingleton {m K : Type*} [Fintype m] [DecidableEq m]
    [Subsingleton m] [Field K] (Q : Matrix ι ι K) (e : m → ι) (a b : m) :
    (Q.submatrix e e)⁻¹ a b = (Q (e a) (e a))⁻¹ := by
  rw [inv_subsingleton, Subsingleton.elim b a, diagonal_apply_eq, Ring.inverse_eq_inv,
    submatrix_apply]

end Matrix
