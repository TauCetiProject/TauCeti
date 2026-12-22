/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
public import Mathlib.Data.Fintype.BigOperators

/-!
# Inverses of principal blocks

Let `Q` be a square matrix over a commutative ring and `A` a finite set of indices whose
principal block `Q_{AA}` is invertible. Splitting the rows `Q_{A,·}` of `Q` into the columns in
`A` and the columns outside `A`, the vector `Q_{AA}⁻¹ (Q v)_A` is `v_A` plus
`Q_{AA}⁻¹ Q_{A,-A} v_{-A}`. This is the block-inverse identity behind conditioning a Gaussian
vector through its precision matrix.

It also records the covariance and cross-product identities for these normalized rows, and, for
a selection `e : r → n` of rows of an `n × r` matrix `x` with square block
`x' = x.submatrix e id`, that the rows `e` of `x * x'⁻¹` form the identity matrix when `x'` is
invertible, and that `x'` is invertible as soon as `x * x'⁻¹` has independent columns.

## Main results

* `Matrix.inv_submatrix_mulVec_submatrix_mulVec_apply`: the entries of `Q_{AA}⁻¹ (Q v)_A`.
* `Matrix.inv_submatrix_mul_mul_inv_mul_transpose`: normalized rows transport `Q⁻¹` to `Q_{AA}⁻¹`.
* `Matrix.inv_submatrix_mul_mul_inv_mul_transpose_submatrix_eq_zero`: the cross product with
  coordinate selectors outside the block vanishes.
* `Matrix.submatrix_mul_nonsing_inv_submatrix`: the rows `e` of `x * x'⁻¹` form the identity
  matrix, entrywise `Matrix.mul_nonsing_inv_submatrix_apply`.
* `Matrix.isUnit_det_submatrix_of_mulVec_injective`: `x'` is invertible if `x * x'⁻¹` has
  independent columns.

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

/-- Normalizing selected rows of an invertible matrix by the inverse principal block transports
the inverse matrix to the inverse principal block. -/
theorem inv_submatrix_mul_mul_inv_mul_transpose {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix ι ι α} (hdet : IsUnit Q.det) (e : m → ι) :
    ((Q.submatrix e e)⁻¹ * Q.submatrix e id) * Q⁻¹ *
        ((Q.submatrix e e)⁻¹ * Q.submatrix e id).transpose = (Q.submatrix e e)⁻¹ := by
  by_cases hblock : IsUnit (Q.submatrix e e).det
  swap
  · rw [nonsing_inv_apply_not_isUnit _ hblock]
    simp
  -- The selected columns of the normalized rows form `Q_{ee}⁻¹ Q_{ee} = 1`.
  have hcol : (Q.submatrix e e)⁻¹ * Q.submatrix e id *
      ((1 : Matrix ι ι α).submatrix e id).transpose = (Q.submatrix e e)⁻¹ * Q.submatrix e e := by
    rw [Matrix.mul_assoc]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = (Q.submatrix e e)⁻¹ * ((1 : Matrix ι ι α).submatrix e id *
        ((Q.submatrix e e)⁻¹ * Q.submatrix e id).transpose) := by
      rw [Matrix.mul_assoc (Q.submatrix e e)⁻¹ (Q.submatrix e id),
        submatrix_id_mul_nonsing_inv hdet,
        Matrix.mul_assoc (Q.submatrix e e)⁻¹ ((1 : Matrix ι ι α).submatrix e id)]
    _ = (Q.submatrix e e)⁻¹ * ((Q.submatrix e e)⁻¹ * Q.submatrix e id *
        ((1 : Matrix ι ι α).submatrix e id).transpose).transpose := by
      rw [transpose_mul ((Q.submatrix e e)⁻¹ * Q.submatrix e id), transpose_transpose]
    _ = (Q.submatrix e e)⁻¹ := by
      rw [hcol, nonsing_inv_mul _ hblock, transpose_one, Matrix.mul_one]

/-- Normalized rows of a matrix have zero cross product, through the inverse matrix, with
coordinate selectors whose indices are disjoint from those rows. This holds even when the matrix
is singular, since its nonsingular inverse is then zero. -/
theorem inv_submatrix_mul_mul_inv_mul_transpose_submatrix_eq_zero {m n : Type*}
    [Fintype m] [DecidableEq m] (Q : Matrix ι ι α)
    (e : m → ι) (f : n → ι) (hef : ∀ a b, e a ≠ f b) :
    ((Q.submatrix e e)⁻¹ * Q.submatrix e id) * Q⁻¹ *
        ((1 : Matrix ι ι α).submatrix f id).transpose = 0 := by
  by_cases hdet : IsUnit Q.det
  swap
  · rw [nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero, Matrix.zero_mul]
  have hselect : (1 : Matrix ι ι α).submatrix e id *
      ((1 : Matrix ι ι α).submatrix f id).transpose = 0 := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, hef a b]
  rw [Matrix.mul_assoc (Q.submatrix e e)⁻¹, submatrix_id_mul_nonsing_inv hdet, Matrix.mul_assoc,
    hselect, Matrix.mul_zero]

section RowSelection

variable {r n : Type*} [Fintype r] [DecidableEq r] {e : r → n} {x : Matrix n r α}

/-- If the block `x' = x.submatrix e id` of the rows `e` of `x` is invertible, the rows `e` of
`x * x'⁻¹` form the identity matrix. -/
theorem submatrix_mul_nonsing_inv_submatrix (h : IsUnit (x.submatrix e id).det) :
    (x * (x.submatrix e id)⁻¹).submatrix e id = 1 := by
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, mul_nonsing_inv _ h]

/-- If the block `x' = x.submatrix e id` of the rows `e` of `x` is invertible, the entry of
`x * x'⁻¹` at the row `e c` and the column `b` is the entry `(c, b)` of the identity matrix. -/
theorem mul_nonsing_inv_submatrix_apply (h : IsUnit (x.submatrix e id).det) (c b : r) :
    (x * (x.submatrix e id)⁻¹) (e c) b = (1 : Matrix r r α) c b :=
  congrFun₂ (submatrix_mul_nonsing_inv_submatrix h) c b

/-- If `x * x'⁻¹`, for the block `x' = x.submatrix e id` of the rows `e` of `x`, has independent
columns, then `x'` is invertible. -/
theorem isUnit_det_submatrix_of_mulVec_injective
    (h : Function.Injective (x * (x.submatrix e id)⁻¹).mulVec) :
    IsUnit (x.submatrix e id).det := by
  -- Otherwise `x'⁻¹ = 0`, and the zero matrix has independent columns only for empty `r`, where
  -- `det x' = 1`.
  cases isEmpty_or_nonempty r
  · simp [det_isEmpty]
  by_contra h0
  rw [nonsing_inv_apply_not_isUnit _ h0, Matrix.mul_zero] at h
  obtain ⟨a⟩ := ‹Nonempty r›
  have h1 : (1 : α) = 0 := by
    simpa using congrFun (h (a₁ := Pi.single a 1) (a₂ := 0) (by simp)) a
  exact h0 (haveI := subsingleton_of_zero_eq_one h1.symm; isUnit_of_subsingleton _)

end RowSelection

end Matrix
