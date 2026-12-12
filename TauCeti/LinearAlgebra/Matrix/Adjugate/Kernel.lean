/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Determinant.ZeroRowSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Adjugate and one-dimensional kernels over a field

Over a field `K`, a square matrix `M : Matrix n n K` with a one-dimensional kernel has rank
`card n - 1`, so some codimension-one minor is nonzero and hence `M.adjugate ≠ 0`
(`Matrix.adjugate_ne_zero_of_finrank_ker_eq_one`). In particular, some column of `M.adjugate` is a
nonzero vector in the kernel of `M` (`Matrix.exists_adjugate_col_mem_ker_ne_zero`).

## Main results

* `Matrix.adjugate_ne_zero_of_finrank_ker_eq_one`: if `dim ker M = 1`, then `M.adjugate ≠ 0`.
* `Matrix.exists_adjugate_col_mem_ker_ne_zero`: if `dim ker M = 1`, some column of `M.adjugate`
  is a nonzero vector in `ker M`.
-/

public section

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- If `dim ker M = 1`, then `M.adjugate ≠ 0`. -/
theorem adjugate_ne_zero_of_finrank_ker_eq_one {M : Matrix n n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1) : M.adjugate ≠ 0 := by
  -- Extract a nonzero minor of size `m = M.rank = card n - 1`.
  have hcard : Fintype.card n = M.rank + 1 := by
    have hr := M.finrank_ker_mulVecLin
    omega
  set m := M.rank
  let e : Fin (m + 1) ≃ n := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨r, c, hrc⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl m)
  let r' : Fin m ↪ Fin (m + 1) := r.trans e.symm.toEmbedding
  let c' : Fin m ↪ Fin (m + 1) := c.trans e.symm.toEmbedding
  have hrc' : ((M.submatrix e e).submatrix r' c').det ≠ 0 := by
    simpa [r', c', submatrix_submatrix, Function.comp_def] using hrc
  -- Reindex the minor along `succAbove` to identify an adjugate entry.
  obtain ⟨i₀, j₀, s, hs⟩ := exists_det_submatrix_succAbove_eq_units_smul (M.submatrix e e) r' c'
  have hminor : ((M.submatrix e e).submatrix i₀.succAbove j₀.succAbove).det ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hs
    exact hrc' hs
  have hadj_e : (M.submatrix e e).adjugate j₀ i₀ ≠ 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hminor
  -- Transfer nonvanishing back along `e`.
  intro hadj
  apply hadj_e
  rw [adjugate_submatrix_equiv_self e M, submatrix_apply, hadj, Matrix.zero_apply]

/-- If `dim ker M = 1`, some column of `M.adjugate` is a nonzero vector in `ker M`. -/
theorem exists_adjugate_col_mem_ker_ne_zero {M : Matrix n n K}
    (hker : Module.finrank K (LinearMap.ker M.mulVecLin) = 1) :
    ∃ k : n, (fun i => M.adjugate i k) ≠ 0 ∧ M *ᵥ (fun i => M.adjugate i k) = 0 := by
  have hadj := adjugate_ne_zero_of_finrank_ker_eq_one hker
  have hcol : ∃ k : n, (fun i => M.adjugate i k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hadj (ext fun i k => congrFun (h k) i)
  obtain ⟨k, hk⟩ := hcol
  have hdet : M.det = 0 := by
    rw [← Matrix.det_mulVecLin, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    rw [hbot, finrank_bot] at hker
    omega
  refine ⟨k, hk, ?_⟩
  have hmul := congrArg (fun N : Matrix n n K => N.col k) (mul_adjugate M)
  rw [col_mul_eq_mulVec_col, hdet, zero_smul, col_zero, Pi.zero_apply, Matrix.col_apply'] at hmul
  exact hmul

end Matrix
