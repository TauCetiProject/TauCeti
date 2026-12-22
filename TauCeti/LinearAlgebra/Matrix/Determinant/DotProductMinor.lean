/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Cofactor and maximal-minor identities weighted by row and column dot products

For a square matrix `A : Matrix (Fin (d + 1)) (Fin (d + 1)) R` over a commutative ring `R` and a
vector `f : Fin (d + 1) → R`, applying `A.adjugate * A = A.det • 1` to `f` yields
`∑ j, (-1) ^ (j + i) * (A j ⬝ᵥ f) * (A.submatrix j.succAbove i.succAbove).det = f i * A.det`.
Bordering a `(d + 1) × d` matrix `B` on the left by a zero column gives the vanishing identity
`∑ j, (-1) ^ j * (B j ⬝ᵥ f) * (B.submatrix j.succAbove id).det = 0`. In particular, whenever all
`d + 1` rows of `B` have dot product `1` with `f` (such as Jouanolou witnesses for a unimodular
tuple `f`), the alternating sum of the `d × d` maximal minors of `B` vanishes, giving the cocycle
condition for Grothendieck symbols. Transposing yields the dual column dot-product identities.

## Main results

* `Matrix.dotProduct_comp_snoc`: a dot product with `Fin.snoc v a` splits off the last entry.
* `Matrix.sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove`: weighted
  cofactor-minor identity along column `i`.
* `Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_of_dotProduct_eq_one`: unit
  dot-product form along column `i`.
* `Matrix.sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id_eq_zero`: vanishing of
  the dot-product-weighted alternating sum of `d × d` maximal minors of a `(d + 1) × d` matrix.
* `Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one`:
  vanishing of the alternating sum of maximal minors when every row has dot product `1` with `f`,
  and its `ℤ`-scalar form
  `Matrix.sum_neg_one_pow_zsmul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one`.
* `Matrix.sum_neg_one_pow_mul_vecMul_mul_det_submatrix_succAbove`,
  `Matrix.sum_neg_one_pow_mul_vecMul_mul_det_submatrix_id_succAbove_eq_zero`,
  `Matrix.sum_neg_one_pow_mul_det_submatrix_id_succAbove_eq_zero_of_vecMul_eq_one`:
  column-dual identities via transposition.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` (`New.Variety.sum_minor_eq_mul_det`,
`New.Variety.detCocycle`, `New.Variety.snocRel.exists_detTensor_boundary_eq`,
`New.Variety.smul_grothendieckSymbol_eq_fractionClass`), generalized to arbitrary row/column dot
product weights, rectangular maximal-minor cocycle identities, and their transpose duals.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The dot product of `g ∘ l` with `f ∘ Fin.snoc v a` splits off the last entry: it is the dot
product of `g ∘ Fin.init l` with `f ∘ v`, plus `g (l (Fin.last d)) * f a`. -/
theorem dotProduct_comp_snoc {α β γ : Type*} [NonUnitalNonAssocSemiring α] (g : γ → α)
    (f : β → α) (l : Fin (d + 1) → γ) (v : Fin d → β) (a : β) :
    (fun j ↦ g (l j)) ⬝ᵥ (fun j ↦ f (Fin.snoc (α := fun _ ↦ β) v a j)) =
      (fun j ↦ g (Fin.init l j)) ⬝ᵥ (fun j ↦ f (v j)) + g (l (Fin.last d)) * f a := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- **Weighted cofactor-minor identity.** For any `(d + 1) × (d + 1)` matrix `A`, vector `f`, and
column index `i`, summing the `(j, i)`-cofactors of `A` weighted by `A j ⬝ᵥ f` yields
`f i * A.det`. -/
theorem sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (f : Fin (d + 1) → R) (i : Fin (d + 1)) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j.val + i.val) * (A j ⬝ᵥ f) *
        (A.submatrix j.succAbove i.succAbove).det =
      f i * A.det := by
  have h : (A.adjugate *ᵥ (A *ᵥ f)) i = (A.det • f) i := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rw [Pi.smul_apply, smul_eq_mul, mul_comm] at h
  rw [← h, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjugate_fin_succ_eq_det_submatrix, mulVec]
  ring

/-- If every row of `A` has dot product `1` with `f`, then the signed sum over `j` of the minors
of `A` omitting row `j` and column `i` equals `f i * A.det`. -/
theorem sum_neg_one_pow_mul_det_submatrix_succAbove_of_dotProduct_eq_one
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (f : Fin (d + 1) → R) (i : Fin (d + 1))
    (h : ∀ j : Fin (d + 1), A j ⬝ᵥ f = 1) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j.val + i.val) * (A.submatrix j.succAbove i.succAbove).det =
      f i * A.det := by
  simpa only [h, mul_one] using
    sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove A f i

/-- **Maximal-minor cocycle identity.** For any `(d + 1) × d` matrix `B` and vector `f : Fin d → R`,
the alternating sum of the `d × d` maximal minors of `B` weighted by the row dot products
`B j ⬝ᵥ f` vanishes. -/
theorem sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id_eq_zero
    (B : Matrix (Fin (d + 1)) (Fin d) R) (f : Fin d → R) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j : ℕ) * (B j ⬝ᵥ f) *
        (B.submatrix j.succAbove id).det = 0 := by
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R := of fun j ↦ Fin.cons 0 (B j)
  have hsub (j : Fin (d + 1)) : A.submatrix j.succAbove Fin.succ = B.submatrix j.succAbove id := by
    ext r c
    simp [A]
  have hdot (j : Fin (d + 1)) : A j ⬝ᵥ Fin.cons 0 f = B j ⬝ᵥ f := by
    simp [A, dotProduct, Fin.sum_univ_succ]
  simpa only [Fin.val_zero, add_zero, Fin.succAbove_zero, Fin.cons_zero, zero_mul, hsub, hdot] using
    sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove A (Fin.cons 0 f) 0

/-- If every row of a `(d + 1) × d` matrix `B` has dot product `1` with `f`, then the alternating
sum of its `d × d` maximal minors vanishes. -/
theorem sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one
    (B : Matrix (Fin (d + 1)) (Fin d) R) (f : Fin d → R)
    (h : ∀ j : Fin (d + 1), B j ⬝ᵥ f = 1) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j : ℕ) * (B.submatrix j.succAbove id).det = 0 := by
  simpa only [h, mul_one] using
    sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id_eq_zero B f

/-- `ℤ`-scalar form of
`sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one`: if every row of
a `(d + 1) × d` matrix `B` has dot product `1` with `f`, then
`∑ j, (-1) ^ j • det (B without row j) = 0`. -/
theorem sum_neg_one_pow_zsmul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one
    (B : Matrix (Fin (d + 1)) (Fin d) R) (f : Fin d → R)
    (h : ∀ j : Fin (d + 1), B j ⬝ᵥ f = 1) :
    ∑ j : Fin (d + 1), (-1 : ℤ) ^ (j : ℕ) • (B.submatrix j.succAbove id).det = 0 := by
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one B f h

/-- Column-dual weighted cofactor-minor identity: summing the `(i, j)`-cofactors of `A` weighted
by `(f ᵥ* A) j` yields `f i * A.det`. -/
theorem sum_neg_one_pow_mul_vecMul_mul_det_submatrix_succAbove
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (f : Fin (d + 1) → R) (i : Fin (d + 1)) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (i.val + j.val) * (f ᵥ* A) j *
        (A.submatrix i.succAbove j.succAbove).det =
      f i * A.det := by
  simpa only [← transpose_submatrix, det_transpose, ← mulVec_transpose, mulVec,
    add_comm _ i.val] using
    sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove Aᵀ f i

/-- Column-dual maximal-minor cocycle identity: for any `d × (d + 1)` matrix `B` and vector
`f : Fin d → R`, the alternating sum of the `d × d` maximal minors of `B` weighted by `(f ᵥ* B) j`
vanishes. -/
theorem sum_neg_one_pow_mul_vecMul_mul_det_submatrix_id_succAbove_eq_zero
    (B : Matrix (Fin d) (Fin (d + 1)) R) (f : Fin d → R) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j : ℕ) * (f ᵥ* B) j *
        (B.submatrix id j.succAbove).det = 0 := by
  simpa only [← transpose_submatrix, det_transpose, ← mulVec_transpose, mulVec] using
    sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id_eq_zero Bᵀ f

/-- If `f ᵥ* B = 1` for a `d × (d + 1)` matrix `B`, then the alternating sum of its `d × d`
maximal minors vanishes. -/
theorem sum_neg_one_pow_mul_det_submatrix_id_succAbove_eq_zero_of_vecMul_eq_one
    (B : Matrix (Fin d) (Fin (d + 1)) R) (f : Fin d → R) (h : f ᵥ* B = 1) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j : ℕ) * (B.submatrix id j.succAbove).det = 0 := by
  simpa only [h, Pi.one_apply, mul_one] using
    sum_neg_one_pow_mul_vecMul_mul_det_submatrix_id_succAbove_eq_zero B f

end Matrix
