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
  have hL : (L.submatrix r id).det ≠ 0 := by
    rw [hprod, ← submatrix_mul_equiv L R r (Equiv.refl _) c, det_mul,
      mul_ne_zero_iff] at hminor
    exact hminor.1
  -- By symmetry the transposed minor `A[c, r]` is nonzero too; its right factor is `R[·, r]`.
  have hRdet : (R.submatrix id r).det ≠ 0 := by
    have hminor' : (A.submatrix c r).det ≠ 0 := by
      rwa [← det_transpose, transpose_submatrix, hA.eq]
    rw [hprod, ← submatrix_mul_equiv L R c (Equiv.refl _) r, det_mul,
      mul_ne_zero_iff] at hminor'
    exact hminor'.2
  have hprincipal : (A.submatrix r r).det ≠ 0 := by
    rw [hprod, ← submatrix_mul_equiv L R r (Equiv.refl _) r, det_mul]
    exact mul_ne_zero hL hRdet
  refine ⟨Finset.univ.map r, by simp, ?_⟩
  rwa [← principalMinor_submatrix A r Finset.univ, principalMinor_univ]

end Matrix
