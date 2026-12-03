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
condition for Grothendieck symbols. Transposing yields the dual column dot-product identities, and
right-multiplication by a `d × d` matrix `M` scales each maximal minor by `M.det` while transporting
witnesses along `f = M *ᵥ g`.

## Main results

* `TauCeti.Matrix.sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove`: weighted
  cofactor-minor identity along column `i`.
* `TauCeti.Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_of_dotProduct_eq_one`,
  `TauCeti.Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_last_of_dotProduct_eq_one`: unit
  dot-product forms (general column `i` and last column `Fin.last d`).
* `TauCeti.Matrix.sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id`: vanishing of
  the dot-product-weighted alternating sum of `d × d` maximal minors of a `(d + 1) × d` matrix.
* `TauCeti.Matrix.sum_neg_one_pow_mul_det_submatrix_succAbove_id_eq_zero_of_dotProduct_eq_one`:
  vanishing of the alternating sum of maximal minors when every row has dot product `1` with `f`.
* `TauCeti.Matrix.sum_neg_one_pow_mul_vecMul_mul_det_submatrix_succAbove`,
  `TauCeti.Matrix.sum_neg_one_pow_mul_vecMul_mul_det_submatrix_id_succAbove`,
  `TauCeti.Matrix.sum_neg_one_pow_mul_det_submatrix_id_succAbove_eq_zero_of_vecMul_eq_one`:
  column-dual identities via transposition.
* `TauCeti.Matrix.det_submatrix_succAbove_id_mul` and
  `TauCeti.Matrix.dotProduct_mul_row_eq_one`: scaling of maximal minors and witness transport.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` (`New.Variety.sum_minor_eq_mul_det`,
`New.Variety.detCocycle`, `New.Variety.snocRel.exists_detTensor_boundary_eq`,
`New.Variety.smul_grothendieckSymbol_eq_fractionClass`), generalized to arbitrary row/column dot
product weights, rectangular maximal-minor cocycle identities, and their transpose duals.
-/

public section

namespace TauCeti.Matrix

open _root_.Matrix

variable {R : Type*} [CommRing R] {d : ℕ}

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
    ∑ j : Fin (d + 1), (-1 : R) ^ (j.val + i.val) *
        (A.submatrix j.succAbove i.succAbove).det =
      f i * A.det := by
  simpa only [h, mul_one] using
    sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove A f i

/-- Specialization of `sum_neg_one_pow_mul_det_submatrix_succAbove_of_dotProduct_eq_one` to the
last column `i = Fin.last d`. -/
theorem sum_neg_one_pow_mul_det_submatrix_succAbove_last_of_dotProduct_eq_one
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (f : Fin (d + 1) → R)
    (h : ∀ j : Fin (d + 1), A j ⬝ᵥ f = 1) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j.val + d) * (A.submatrix j.succAbove Fin.castSucc).det =
      f (Fin.last d) * A.det := by
  simpa only [Fin.val_last, Fin.succAbove_last] using
    sum_neg_one_pow_mul_det_submatrix_succAbove_of_dotProduct_eq_one A f (Fin.last d) h

/-- **Dot-product-weighted maximal-minor cocycle identity.** For any `(d + 1) × d` matrix `B` and
vector `f : Fin d → R`, the alternating sum of the `d × d` maximal minors of `B` weighted by
`B j ⬝ᵥ f` is zero. -/
theorem sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id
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
    sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id B f

/-- Column-dual weighted cofactor-minor identity: summing the `(i, j)`-cofactors of `A` weighted
by `(f ᵥ* A) j` yields `f i * A.det`. -/
theorem sum_neg_one_pow_mul_vecMul_mul_det_submatrix_succAbove
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) (f : Fin (d + 1) → R) (i : Fin (d + 1)) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (i.val + j.val) * (f ᵥ* A) j *
        (A.submatrix i.succAbove j.succAbove).det =
      f i * A.det := by
  have h := sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove Aᵀ f i
  rw [det_transpose] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (Aᵀ.submatrix j.succAbove i.succAbove).det =
      (A.submatrix i.succAbove j.succAbove).det := by
    rw [← det_transpose, transpose_submatrix, transpose_transpose]
  have hdot : Aᵀ j ⬝ᵥ f = (f ᵥ* A) j := by simp [vecMul, dotProduct, mul_comm]
  rw [hsub, hdot, add_comm i.val j.val]

/-- Column-dual maximal-minor cocycle identity: for any `d × (d + 1)` matrix `B` and vector
`f : Fin d → R`, the alternating sum of the `d × d` maximal minors of `B` weighted by `(f ᵥ* B) j`
vanishes. -/
theorem sum_neg_one_pow_mul_vecMul_mul_det_submatrix_id_succAbove
    (B : Matrix (Fin d) (Fin (d + 1)) R) (f : Fin d → R) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j : ℕ) * (f ᵥ* B) j *
        (B.submatrix id j.succAbove).det = 0 := by
  rw [← sum_neg_one_pow_mul_dotProduct_mul_det_submatrix_succAbove_id Bᵀ f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (Bᵀ.submatrix j.succAbove id).det = (B.submatrix id j.succAbove).det := by
    rw [← det_transpose, transpose_submatrix, transpose_transpose]
  have hdot : Bᵀ j ⬝ᵥ f = (f ᵥ* B) j := by simp [vecMul, dotProduct, mul_comm]
  rw [hsub, hdot]

/-- If `f ᵥ* B = 1` for a `d × (d + 1)` matrix `B`, then the alternating sum of its `d × d`
maximal minors vanishes. -/
theorem sum_neg_one_pow_mul_det_submatrix_id_succAbove_eq_zero_of_vecMul_eq_one
    (B : Matrix (Fin d) (Fin (d + 1)) R) (f : Fin d → R) (h : f ᵥ* B = 1) :
    ∑ j : Fin (d + 1), (-1 : R) ^ (j : ℕ) * (B.submatrix id j.succAbove).det = 0 := by
  simpa only [h, Pi.one_apply, mul_one] using
    sum_neg_one_pow_mul_vecMul_mul_det_submatrix_id_succAbove B f

/-- Right-multiplying a `(d + 1) × d` matrix `B` by a `d × d` matrix `M` scales every `d × d`
maximal minor of `B` by `M.det`. -/
theorem det_submatrix_succAbove_id_mul (B : Matrix (Fin (d + 1)) (Fin d) R)
    (M : Matrix (Fin d) (Fin d) R) (j : Fin (d + 1)) :
    ((B * M).submatrix j.succAbove id).det = (B.submatrix j.succAbove id).det * M.det := by
  have hsub : (B * M).submatrix j.succAbove id = B.submatrix j.succAbove id * M := by
    ext r c; simp [Matrix.mul_apply]
  rw [hsub, det_mul]

/-- Transport of unit-dot-product witnesses along a linear change of coordinates `f = M *ᵥ g`: if
every row of `B` has dot product `1` with `f`, then every row of `B * M` has dot product `1` with
`g`. -/
theorem dotProduct_mul_row_eq_one {m : Type*} (B : Matrix m (Fin d) R)
    (M : Matrix (Fin d) (Fin d) R) {f g : Fin d → R} (hM : f = M *ᵥ g)
    (h : ∀ j, B j ⬝ᵥ f = 1) (j : m) :
    (B * M) j ⬝ᵥ g = 1 := by
  have h' : ((B * M) *ᵥ g) j = (B *ᵥ f) j := by rw [← mulVec_mulVec, hM]
  exact h'.trans (h j)

end TauCeti.Matrix
