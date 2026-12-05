/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Finite exponential and logarithm of triangular matrices

The finite exponential carries strictly upper-triangular matrices to upper-unitriangular
matrices. The finite logarithm carries upper-unitriangular matrices to strictly
upper-triangular matrices. These results let the finite exponential/logarithm identities be
restricted to these matrix spaces over rational algebras, including nonreduced algebras.
More generally, the finite exponential of a strictly block-triangular matrix agrees with the
identity on and below the diagonal blocks, and so has determinant one.

## Main results

* `Matrix.StrictBlockTriangular.exp_apply_of_le`: if `M` is strictly block triangular for
  `b`, then `IsNilpotent.exp M i j = (1 : Matrix n n R) i j` whenever `b j ≤ b i`.
* `Matrix.StrictBlockTriangular.det_exp_eq_one`: the finite exponential of a strictly
  block-triangular matrix over a commutative ring has determinant one.
* `Matrix.IsUpperTriangular.isUpperUnitriangular_exp`: the finite exponential of a strictly
  upper-triangular matrix is upper unitriangular.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §17.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `Matrix.StrictBlockTriangular.exp_apply_of_le`
  and `Matrix.StrictBlockTriangular.det_exp_eq_one` are adapted from
  `New.DiscreteSeries.exp_apply_eq_one_apply_of_le` and
  `New.DiscreteSeries.isBorelMatrix_exp_neg_lowerMask` in
  `src/New/Appendix/DiscreteSeries/OneMinor.lean`.
-/

public section

namespace Matrix

open Finset

section StrictBlockTriangular

variable {R n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] {b : n → α}

/-- If `M` is strictly block triangular for a ranking `b : n → α` (not necessarily injective),
then its finite exponential agrees with the identity matrix wherever `b j ≤ b i`. In particular,
`IsNilpotent.exp M` is block triangular for `b` with identity diagonal blocks. -/
theorem StrictBlockTriangular.exp_apply_of_le [Ring R] [Module ℚ R] {M : Matrix n n R}
    (hM : M.StrictBlockTriangular b) {i j : n} (hij : b j ≤ b i) :
    IsNilpotent.exp M i j = (1 : Matrix n n R) i j := by
  rw [IsNilpotent.exp_eq_sum (pow_card_eq_zero_of_apply_eq_zero_of_le (M := M) fun _ _ h ↦ hM h),
    Matrix.sum_apply, sum_eq_single_of_mem 0 (mem_range.2 (Fintype.card_pos_iff.2 ⟨i⟩))]
  · simp
  · intro k _ hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Matrix.smul_apply, pow_succ', hM.mul_blockTriangular (hM.blockTriangular.pow m) hij,
      smul_zero]

/-- The finite exponential of a strictly block-triangular matrix over a commutative ring has
determinant one: it is block triangular with identity diagonal blocks. -/
theorem StrictBlockTriangular.det_exp_eq_one [CommRing R] [Module ℚ R] {M : Matrix n n R}
    (hM : M.StrictBlockTriangular b) : (IsNilpotent.exp M).det = 1 := by
  have hbt : (IsNilpotent.exp M).BlockTriangular b := fun i j hij ↦ by
    rw [hM.exp_apply_of_le hij.le, one_apply_ne fun h ↦ hij.ne (congrArg b h).symm]
  rw [hbt.det]
  refine prod_eq_one fun a _ ↦ ?_
  have hdiag : (IsNilpotent.exp M).toSquareBlock b a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simpa only [toSquareBlock_def, toBlock_apply, Matrix.one_apply, Subtype.mk.injEq] using
      hM.exp_apply_of_le (le_of_eq (hj.trans hi.symm))
  rw [hdiag, det_one]

end StrictBlockTriangular

variable {R m : Type*} [Ring R] [Module ℚ R] [Fintype m] [LinearOrder m]

/-- The finite exponential of a strictly upper-triangular matrix is upper unitriangular. -/
theorem IsUpperTriangular.isUpperUnitriangular_exp {M : Matrix m m R}
    (hM : M.IsUpperTriangular) (hdiag : ∀ i, M i i = 0) :
    (IsNilpotent.exp M).IsUpperUnitriangular := by
  classical
  have hs : M.StrictBlockTriangular id := fun i j hji ↦
    hji.lt_or_eq.elim (fun h ↦ hM h) fun h ↦ by
      obtain rfl : j = i := h
      exact hdiag j
  refine (isUpperUnitriangular_def _).2 ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [hs.exp_apply_of_le hji.le]
    exact one_apply_ne (show i ≠ j from hji.ne')
  · rw [hs.exp_apply_of_le le_rfl, one_apply_eq]

/-- The finite exponential of an upper-unitriangular matrix minus one is upper unitriangular. -/
theorem IsUpperUnitriangular.isUpperUnitriangular_exp_sub_one {M : Matrix m m R}
    (hM : M.IsUpperUnitriangular) : (IsNilpotent.exp (M - 1)).IsUpperUnitriangular :=
  hM.isUpperTriangular_sub_one.isUpperUnitriangular_exp hM.sub_one_apply_diag

/-- The finite logarithm of an upper-triangular matrix is upper triangular. -/
theorem IsUpperTriangular.isUpperTriangular_log {M : Matrix m m R}
    (hM : M.IsUpperTriangular) : (IsNilpotent.log M).IsUpperTriangular := by
  classical
  rw [IsNilpotent.log_def]
  intro i j hji
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact sum_eq_zero fun k _ ↦ by
    rw [((hM.sub blockTriangular_one).pow k) hji, smul_zero]

/-- The diagonal of the finite logarithm of an upper-unitriangular matrix vanishes. -/
@[simp]
theorem IsUpperUnitriangular.log_apply_diag {M : Matrix m m R}
    (hM : M.IsUpperUnitriangular) (i : m) : IsNilpotent.log M i i = 0 := by
  classical
  rw [IsNilpotent.log_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply,
    pow_apply_diag_of_isUpperTriangular hM.isUpperTriangular_sub_one,
    hM.sub_one_apply_diag]
  apply sum_eq_zero
  intro k _
  by_cases hk : k = 0 <;> simp [hk]

end Matrix
