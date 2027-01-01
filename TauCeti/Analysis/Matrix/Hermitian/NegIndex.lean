/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Signature.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.NegIndex
import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity

/-!
# The index of a real symmetric matrix

For a real symmetric matrix `A` the characteristic polynomial is `∏ᵢ (X - λᵢ)` over the eigenvalues
`λᵢ`, so its index `Matrix.negIndex A`, the number of negative roots of the characteristic
polynomial, is the number of negative eigenvalues counted with multiplicity. This file records the
two facts about the index that the count of critical points by index uses:

* the sign of the determinant is `(-1)` to the power of the index, so that
  `(-1) ^ A.negIndex * |det A| = det A`;
* the index is locally constant on the nonsingular symmetric matrices. For a nonsingular `A` the
  signature is `n - 2 · index`, and the signature is locally constant at `A`
  (`Matrix.IsHermitian.eventually_signature_eq`).

## Main results

* `Matrix.IsHermitian.negIndex_eq_card_eigenvalues_neg`: the index is the number of negative
  eigenvalues.
* `Matrix.IsHermitian.neg_one_pow_negIndex_mul_abs_det`: `(-1) ^ A.negIndex * |det A| = det A`.
* `Matrix.IsHermitian.signature_eq_card_sub_two_mul_negIndex`: for nonsingular `A` the signature is
  `n - 2 · A.negIndex`.
* `Matrix.IsHermitian.eventually_negIndex_eq`: the index is constant on the symmetric matrices near
  a nonsingular symmetric matrix.
-/

public section

open Filter Topology

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The index of a real symmetric matrix is its number of negative eigenvalues, counted with
multiplicity. -/
theorem negIndex_eq_card_eigenvalues_neg (hA : A.IsHermitian) :
    A.negIndex = (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card :=
  negIndex_of_charpoly_eq_prod (by simpa using hA.charpoly_eq)

/-- The determinant of a real symmetric matrix has the sign `(-1) ^ A.negIndex`. -/
theorem neg_one_pow_negIndex_mul_abs_det (hA : A.IsHermitian) :
    (-1) ^ A.negIndex * |A.det| = A.det := by
  have hsign (i : ι) :
      (if hA.eigenvalues i < 0 then (-1 : ℝ) else 1) * |hA.eigenvalues i| = hA.eigenvalues i := by
    split_ifs with h
    · rw [abs_of_neg h, neg_one_mul, neg_neg]
    · rw [abs_of_nonneg (not_lt.mp h), one_mul]
  have hdet : A.det = ∏ i, hA.eigenvalues i := by simpa using hA.det_eq_prod_eigenvalues
  rw [hA.negIndex_eq_card_eigenvalues_neg, hdet, Finset.abs_prod]
  conv_rhs => rw [← Finset.prod_congr rfl fun i _ ↦ hsign i]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- For a nonsingular real symmetric matrix of size `n`, the signature is `n - 2 · A.negIndex`:
no eigenvalue vanishes, so the eigenvalues that are not negative are positive. -/
theorem signature_eq_card_sub_two_mul_negIndex (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    hA.signature = Fintype.card ι - 2 * A.negIndex := by
  have hne (i : ι) : hA.eigenvalues i ≠ 0 := by
    have h : ∏ j, hA.eigenvalues j ≠ 0 := by simpa [hA.det_eq_prod_eigenvalues] using hdet
    exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  have hterm (i : ι) :
      (if 0 < hA.eigenvalues i then (1 : ℤ) else if hA.eigenvalues i < 0 then -1 else 0) =
        1 - 2 * if hA.eigenvalues i < 0 then 1 else 0 := by
    rcases (hne i).lt_or_gt with h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, not_lt.mpr h.le]
  rw [signature_def, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, hA.negIndex_eq_card_eigenvalues_neg]
  simp

/-- **The index is locally constant at a nonsingular symmetric matrix.** Every real symmetric
matrix near a nonsingular real symmetric matrix `A` has the index of `A`. -/
theorem eventually_negIndex_eq (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.negIndex = A.negIndex := by
  have hdet' : ∀ᶠ B in 𝓝 A, B.det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt).eventually_ne hdet
  filter_upwards [hA.eventually_signature_eq (isUnit_iff_ne_zero.mpr hdet), hdet'] with
    B hB hBdet hBh
  have h := hB hBh
  rw [hBh.signature_eq_card_sub_two_mul_negIndex hBdet,
    hA.signature_eq_card_sub_two_mul_negIndex hdet] at h
  omega

end Matrix.IsHermitian
