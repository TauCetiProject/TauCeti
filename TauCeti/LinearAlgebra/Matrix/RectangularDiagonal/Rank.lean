/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Basic
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The rank of a rectangular diagonal matrix

Over an integral domain, the rank of a rectangular diagonal matrix `D` is the number of its nonzero
diagonal entries (`Matrix.rectDiag`). If its zero diagonal entries come last, the nonzero ones are
therefore the first `rank D`, and the rank is that of every matrix `M = U * D * V` with `U` and `V`
invertible.

## Main results

* `Matrix.IsRectDiag.rank_eq_card`: the rank is the number of nonzero diagonal entries.
* `Matrix.IsRectDiag.rectDiag_ne_zero_iff_lt_rank`: if the zero diagonal entries of `D` come last
  and `M = U * D * V`, the nonzero ones are the first `rank M`.
-/

public section

open Finset

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ} {D : Matrix (Fin m) (Fin n) R}

/-- **Rank of a rectangular diagonal matrix.** Over an integral domain, it is the number of nonzero
diagonal entries. This is the rectangular form of `Matrix.rank_diagonal`. -/
theorem IsRectDiag.rank_eq_card [DecidableEq R] (hD : D.IsRectDiag) :
    D.rank = #{i | D.rectDiag i ≠ 0} := by
  -- the kernel is parameterized by the columns whose diagonal entry vanishes
  have h := D.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, hD.kerEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h
  have hsplit := card_filter_add_card_filter_not (s := univ) fun j ↦ Dᵀ.rectDiag j = 0
  rw [card_univ, ← h, add_comm] at hsplit
  rw [← Nat.add_right_cancel hsplit]
  -- the nonzero diagonal entries counted by columns are those counted by rows
  have hn {j : Fin n} (hj : Dᵀ.rectDiag j ≠ 0) : (j : ℕ) < m :=
    not_imp_comm.1 (rectDiag_of_not_lt Dᵀ) hj
  have hm {i : Fin m} (hi : D.rectDiag i ≠ 0) : (i : ℕ) < n :=
    not_imp_comm.1 (rectDiag_of_not_lt D) hi
  refine card_bij' (fun j hj ↦ ⟨j, hn (mem_filter.1 hj).2⟩) (fun i hi ↦ ⟨i, hm (mem_filter.1 hi).2⟩)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rw [mem_filter_univ, D.rectDiag_eq_rectDiag_transpose (j := j) rfl]
    exact (mem_filter.1 hj).2
  · rw [mem_filter_univ, ← D.rectDiag_eq_rectDiag_transpose (i := i) rfl]
    exact (mem_filter.1 hi).2

/-- **The nonzero diagonal entries are the first `rank M`.** Let `M = U * D * V` over an integral
domain, with `U` and `V` invertible and `D` rectangular diagonal whose zero diagonal entries come
last. Then the diagonal entry of row `i` is nonzero if and only if `i < rank M`. -/
theorem IsRectDiag.rectDiag_ne_zero_iff_lt_rank (hD : D.IsRectDiag)
    (hd : ∀ ⦃i j : Fin m⦄, i ≤ j → D.rectDiag i = 0 → D.rectDiag j = 0) {U : GL (Fin m) R}
    {V : GL (Fin n) R} {M : Matrix (Fin m) (Fin n) R} (h : M = U.val * D * V.val) (i : Fin m) :
    D.rectDiag i ≠ 0 ↔ (i : ℕ) < M.rank := by
  classical
  rw [h, rank_mul_eq_left_of_isUnit_det _ _ (isUnits_det_units _),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnits_det_units _), hD.rank_eq_card]
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun i ↦ D.rectDiag i ≠ 0)
    fun _ _ hij ↦ mt (hd hij)).symm

end Matrix
