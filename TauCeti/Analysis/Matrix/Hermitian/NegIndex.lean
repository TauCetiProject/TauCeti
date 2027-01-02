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
polynomial, is the number of negative eigenvalues counted with multiplicity. The signature is then
`rank A - 2 · index`, and the index is locally constant on the nonsingular symmetric matrices: for a
nonsingular `A` the rank is the size `n`, and the signature is locally constant at `A`
(`Matrix.IsHermitian.eventually_signature_eq`). The sign of the determinant,
`(-1) ^ A.negIndex * |det A| = det A`, holds for every real square matrix and is
`Matrix.neg_one_pow_negIndex_mul_abs_det`.

## Main results

* `Matrix.IsHermitian.negIndex_eq_card_eigenvalues_neg`: the index is the number of negative
  eigenvalues.
* `Matrix.IsHermitian.signature_eq_rank_sub_two_mul_negIndex`: the signature is
  `rank A - 2 · A.negIndex`.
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

/-- The signature of a real symmetric matrix is `rank A - 2 · A.negIndex`: the rank counts the
nonzero eigenvalues, and the signature counts the positive ones against the negative ones. -/
theorem signature_eq_rank_sub_two_mul_negIndex (hA : A.IsHermitian) :
    hA.signature = A.rank - 2 * A.negIndex := by
  have hterm (i : ι) :
      (if 0 < hA.eigenvalues i then (1 : ℤ) else if hA.eigenvalues i < 0 then -1 else 0) =
        (if hA.eigenvalues i ≠ 0 then 1 else 0) - 2 * if hA.eigenvalues i < 0 then 1 else 0 := by
    rcases lt_trichotomy (hA.eigenvalues i) 0 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [signature_def, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, hA.negIndex_eq_card_eigenvalues_neg,
    hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

/-- **The index is locally constant at a nonsingular symmetric matrix.** Every real symmetric
matrix near a nonsingular real symmetric matrix `A` has the index of `A`. -/
theorem eventually_negIndex_eq (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.negIndex = A.negIndex := by
  have hdet' : ∀ᶠ B in 𝓝 A, B.det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt).eventually_ne hdet
  filter_upwards [hA.eventually_signature_eq (isUnit_iff_ne_zero.mpr hdet), hdet'] with
    B hB hBdet hBh
  have h := hB hBh
  rw [hBh.signature_eq_rank_sub_two_mul_negIndex, hA.signature_eq_rank_sub_two_mul_negIndex,
    rank_of_isUnit B ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hBdet)),
    rank_of_isUnit A ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet))] at h
  omega

end Matrix.IsHermitian
