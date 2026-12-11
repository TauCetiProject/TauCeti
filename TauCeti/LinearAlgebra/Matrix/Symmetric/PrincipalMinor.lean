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
  -- The rows indexed by `r` have full rank. By symmetry, so do the columns indexed by `r`.
  have hrows : (A.submatrix r id).rank = k := by
    apply le_antisymm ((rank_submatrix_le A _ _).trans hk.le)
    have h := (A.submatrix r id).rank_submatrix_le id c
    simpa [submatrix_submatrix, rank_of_det_ne_zero hminor] using h
  have hcols : (A.submatrix id r).rank = k := by
    calc
      (A.submatrix id r).rank = (A.submatrix r id).rank := by
        rw [← rank_transpose (A.submatrix r id), transpose_submatrix, hA.eq]
      _ = k := hrows
  have hR : (R.submatrix id r).rank = k := by
    apply le_antisymm (by simpa using (R.submatrix id r).rank_le_card_width)
    rw [hprod, ← submatrix_mul_equiv L R id (Equiv.refl _) r, Equiv.coe_refl,
      submatrix_id_id] at hcols
    exact hcols.symm.le.trans (rank_mul_le_right L _)
  have hRdet : (R.submatrix id r).det ≠ 0 :=
    (isUnit_iff_isUnit_det _ |>.mp
      (mulVec_injective_iff_isUnit.mp ((rank_eq_card_iff_mulVec_injective _).mp
        (by simpa using hR)))).ne_zero
  have hprincipal : (A.submatrix r r).det ≠ 0 := by
    rw [hprod, ← submatrix_mul_equiv L R r (Equiv.refl _) r, det_mul]
    exact mul_ne_zero hL hRdet
  refine ⟨Finset.univ.map r, by simp, ?_⟩
  rwa [← principalMinor_submatrix A r Finset.univ, principalMinor_univ]

end Matrix
