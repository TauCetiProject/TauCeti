/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Principal minors of symmetric matrices

A symmetric matrix has a nonsingular principal submatrix of order equal to its rank.

## Provenance

The theorem and its proof, through a rank factorization `A = L * R` and the transposed minor, are
from Vilin97's formalization of star complements in
[TauCetiProject/TauCeti#58416](https://github.com/TauCetiProject/TauCeti/pull/58416).
-/

public section

namespace Matrix

variable {n K : Type*} [Field K] [Finite n] [DecidableEq n] {A : Matrix n n K}

/-- A symmetric matrix has a nonzero principal minor of order equal to its rank. -/
theorem IsSymm.exists_finset_card_eq_rank_and_principalMinor_ne_zero (hA : A.IsSymm) :
    ∃ s : Finset n, s.card = A.rank ∧ A.principalMinor s ≠ 0 := by
  let := Fintype.ofFinite n
  generalize hk : A.rank = k
  obtain ⟨r, c, hminor⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp hk.ge
  obtain ⟨L, R, hprod⟩ := A.exists_eq_mul_of_rank_le hk.le
  -- Every minor of `A = L * R` of order `k` factors through the two square factors.
  have hdet (p q : Fin k ↪ n) :
      (A.submatrix p q).det = (L.submatrix p id).det * (R.submatrix id q).det := by
    rw [hprod, submatrix_mul L R p id q Function.bijective_id, det_mul]
  -- By symmetry the transposed minor `A[c, r]` is nonzero too; its right factor is `R[·, r]`.
  have hminor' : (A.submatrix c r).det ≠ 0 := by
    rwa [← det_transpose, transpose_submatrix, hA.eq]
  rw [hdet r c] at hminor
  rw [hdet c r] at hminor'
  refine ⟨Finset.univ.map r, by simp, ?_⟩
  rw [← principalMinor_submatrix A r Finset.univ, principalMinor_univ, hdet r r]
  exact mul_ne_zero (left_ne_zero_of_mul hminor) (right_ne_zero_of_mul hminor')

end Matrix
