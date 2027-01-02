/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.UpdateCol
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Adjugates and kernels of singular matrices

The columns of the adjugate of a singular matrix `M` lie in the right kernel of `M` and its rows in
the left kernel, over any commutative ring. Over a field, the adjugate of a singular matrix is a
multiple of `v wᵀ` for any nonzero vectors `v` and `w` of the right and the left kernel
(`Matrix.exists_adjugate_eq_smul_vecMulVec`); it is zero when the kernel has dimension at least two.

Over a field `K`, a square matrix `M : Matrix n n K` with a one-dimensional kernel has rank
`card n - 1`, so some codimension-one minor is nonzero and hence `M.adjugate ≠ 0`
(`Matrix.adjugate_ne_zero_of_finrank_ker_eq_one`). In particular, some column of `M.adjugate` is a
nonzero vector in the kernel of `M` (`Matrix.exists_adjugate_col_mem_ker_ne_zero`).

## Main results

* `Matrix.mulVec_adjugate_col_eq_zero`, `Matrix.adjugate_row_vecMul_eq_zero`: the columns and the
  rows of the adjugate of a singular matrix lie in its right and its left kernel.
* `Matrix.adjugate_ne_zero_of_finrank_ker_eq_one`: if `dim ker M = 1`, then `M.adjugate ≠ 0`.
* `Matrix.adjugate_ne_zero_of_card_le_rank_add_one`: if `M` has positive size and corank at most
  one, then `M.adjugate ≠ 0`.
* `Matrix.exists_adjugate_col_mem_ker_ne_zero`: if `dim ker M = 1`, some column of `M.adjugate`
  is a nonzero vector in `ker M`.
* `Matrix.exists_adjugate_eq_smul_vecMulVec`: if `M v = 0` and `wᵀ M = 0` with `v` and `w` nonzero,
  then `M.adjugate` is a multiple of `v wᵀ`.
-/

public section

namespace Matrix

section CommRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {M : Matrix n n R}

/-- The columns of the adjugate of a singular matrix lie in its kernel. -/
theorem mulVec_adjugate_col_eq_zero (h : M.det = 0) (b : n) : M *ᵥ M.adjugate.col b = 0 := by
  simpa using range_adjugate_mulVecLin_le_ker h ⟨Pi.single b 1, rfl⟩

/-- The rows of the adjugate of a singular matrix lie in its left kernel. -/
theorem adjugate_row_vecMul_eq_zero (h : M.det = 0) (a : n) : M.adjugate.row a ᵥ* M = 0 := by
  simpa [← adjugate_transpose, mulVec_transpose] using
    mulVec_adjugate_col_eq_zero (M := Mᵀ) (by rwa [det_transpose]) a

end CommRing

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

/-- If a nonempty square matrix `M` over a field has corank at most one, then `M.adjugate ≠ 0`. -/
theorem adjugate_ne_zero_of_card_le_rank_add_one [Nonempty n] {M : Matrix n n K}
    (h : Fintype.card n ≤ M.rank + 1) : M.adjugate ≠ 0 := by
  have hr := M.finrank_ker_mulVecLin
  rcases M.rank_le_card_width.lt_or_eq with hlt | heq
  · exact adjugate_ne_zero_of_finrank_ker_eq_one (by omega)
  · intro h0
    obtain ⟨i⟩ := ‹Nonempty n›
    exact (rank_eq_card_iff_det_ne_zero M).mp heq
      (by simpa [h0] using (congrFun₂ M.mul_adjugate i i).symm)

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
  exact ⟨k, hk, mulVec_adjugate_col_eq_zero hdet k⟩

/-- The adjugate of a singular matrix has rank at most one: if `v` and `w` are nonzero vectors
with `M v = 0` and `wᵀ M = 0`, then `adj M` is a multiple of `v wᵀ`. The multiple is zero when the
kernel of `M` has dimension at least two. -/
theorem exists_adjugate_eq_smul_vecMulVec {M : Matrix n n K} {v w : n → K} (hv : v ≠ 0)
    (hMv : M *ᵥ v = 0) (hw : w ≠ 0) (hwM : w ᵥ* M = 0) :
    ∃ t : K, M.adjugate = t • vecMulVec v w := by
  by_cases hadj : M.adjugate = 0
  · exact ⟨0, by simp [hadj]⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, M.adjugate i j ≠ 0 := by
    by_contra! h
    exact hadj (ext h)
  have hdet : M.det = 0 := exists_mulVec_eq_zero_iff.1 ⟨v, hv, hMv⟩
  -- A vector in the kernel of `M` is determined by its entry at `i`, because the minor
  -- `adj M i j` is the determinant of `M` with row `j` replaced by `eᵢ`; similarly on the left.
  have hker : ∀ x, M *ᵥ x = 0 → x i = 0 → x = 0 := fun x hx hxi ↦ by
    refine eq_zero_of_mulVec_eq_zero (M := M.updateRow j (Pi.single i 1))
      (by rwa [← adjugate_apply]) ?_
    simp [updateRow_mulVec, hx, hxi]
  have hker' : ∀ x, x ᵥ* M = 0 → x j = 0 → x = 0 := fun x hx hxj ↦ by
    refine eq_zero_of_vecMul_eq_zero (M := M.updateCol i (Pi.single j 1)) ?_ ?_
    · rwa [det_updateCol_single_one]
    · simp [vecMul_updateCol, hx, hxj]
  have hvi : v i ≠ 0 := fun h ↦ hv (hker v hMv h)
  have hwj : w j ≠ 0 := fun h ↦ hw (hker' w hwM h)
  have hcol (a b : n) : M.adjugate a b * v i = v a * M.adjugate i b := by
    have hx := mulVec_adjugate_col_eq_zero hdet b
    have := congrFun (hker (v i • M.adjugate.col b - M.adjugate i b • v)
      (by simp [mulVec_sub, mulVec_smul, hx, hMv]) (by simp [mul_comm])) a
    simp only [Pi.sub_apply, Pi.smul_apply, col_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  have hrow (b : n) : M.adjugate i b * w j = M.adjugate i j * w b := by
    have hx := adjugate_row_vecMul_eq_zero hdet i
    have := congrFun (hker' (w j • M.adjugate.row i - M.adjugate i j • w)
      (by simp [sub_vecMul, smul_vecMul, hx, hwM]) (by simp [mul_comm])) b
    simp only [Pi.sub_apply, Pi.smul_apply, row_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  refine ⟨M.adjugate i j / (v i * w j), ?_⟩
  ext a b
  rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hvi hwj)]
  linear_combination w j * hcol a b + v a * hrow b

end Matrix
