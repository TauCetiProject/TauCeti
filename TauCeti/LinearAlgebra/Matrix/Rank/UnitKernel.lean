/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unit rows in the left kernel of rectangular matrices

A matrix of rank less than its row count admits a unit left null vector for the standard
Hermitian form. For two matrices, it suffices that their horizontal concatenation has rank
less than its row count. This follows in particular when the total column count fits and the
first matrix has a nonzero right null vector.

## Provenance

The common-kernel argument adapts `New.Exchange.exists_unit_dotProduct_col_eq_zero` from
[lsernau/grh-lean, `NegativeIndices.lean` at `72fead1`][negative-indices]
(Apache 2.0, Copyright 2026 Anthropic, PBC).

[negative-indices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/NegativeIndices.lean
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-- A matrix of rank less than its row count has a unit row in its left kernel. -/
theorem exists_vecMul_eq_zero_and_dotProduct_self_star_eq_one_of_rank_lt_card
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] (A : Matrix m n 𝕜) (hrank : A.rank < Fintype.card m) :
    ∃ r : m → 𝕜, r ᵥ* A = 0 ∧ r ⬝ᵥ star r = 1 := by
  classical
  let S := Submodule.span 𝕜 (Set.range A.col)
  have hS : S < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ hrank.ne (by
    rw [← finrank_span_range_col, show Submodule.span 𝕜 (Set.range A.col) = ⊤ from h,
      finrank_top, Module.finrank_fintype_fun_eq_card])
  obtain ⟨f, hf, hker⟩ := S.exists_le_ker_of_lt_top hS
  let r := (dotProductEquiv 𝕜 m).symm f
  have he : dotProductEquiv 𝕜 m r = f := LinearEquiv.apply_symm_apply _ _
  have hr : r ≠ 0 := fun h ↦ hf (by simpa only [h, map_zero] using he.symm)
  have hzero : r ᵥ* A = 0 := funext fun j ↦ calc
    r ⬝ᵥ A.col j = f (A.col j) := DFunLike.congr_fun he _
    _ = 0 := hker (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨d, hd, hd₂⟩ :=
    RCLike.exists_ofReal_mul_self_eq_of_pos (dotProduct_self_star_pos_iff.mpr hr)
  have hd₀ : (d : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd.ne'
  refine ⟨(d : 𝕜)⁻¹ • r, by rw [smul_vecMul, hzero, smul_zero], ?_⟩
  simp only [star_smul, star_inv₀, RCLike.star_def, RCLike.conj_ofReal, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ← hd₂]
  field_simp

/-- Two matrices admit a common unit left null vector if their horizontal concatenation
has rank less than its row count. -/
theorem exists_vecMul_eq_zero_and_eq_zero_and_dotProduct_self_star_eq_one_of_rank_fromCols_lt_card
    {𝕜 m b a : Type*} [RCLike 𝕜] [Fintype m] (X : Matrix m b 𝕜) (Y : Matrix m a 𝕜)
    (h : (fromCols X Y).rank < Fintype.card m) :
    ∃ r : m → 𝕜, r ᵥ* X = 0 ∧ r ᵥ* Y = 0 ∧ r ⬝ᵥ star r = 1 := by
  obtain ⟨r, hr, hunit⟩ :=
    (fromCols X Y).exists_vecMul_eq_zero_and_dotProduct_self_star_eq_one_of_rank_lt_card h
  rw [vecMul_fromCols] at hr
  exact ⟨r, funext fun j ↦ congrFun hr (Sum.inl j), funext fun j ↦ congrFun hr (Sum.inr j), hunit⟩

/-- Two matrices admit a common unit left null vector if the first has a nonzero right null
vector and their total column count is at most the row count. -/
theorem exists_vecMul_eq_zero_and_eq_zero_and_dotProduct_self_star_eq_one_of_mulVec_eq_zero
    {𝕜 m b a : Type*} [RCLike 𝕜] [Fintype m] [Fintype b] [Fintype a]
    (X : Matrix m b 𝕜) (Y : Matrix m a 𝕜)
    (hcard : Fintype.card b + Fintype.card a ≤ Fintype.card m)
    {v : b → 𝕜} (hv : v ≠ 0) (hX : X *ᵥ v = 0) :
    ∃ r : m → 𝕜, r ᵥ* X = 0 ∧ r ᵥ* Y = 0 ∧ r ⬝ᵥ star r = 1 := by
  let A := fromCols X Y
  have hker : A *ᵥ Sum.elim v 0 = 0 := by simp [A, fromCols_mulVec, hX]
  have hne : Sum.elim v (0 : a → 𝕜) ≠ 0 := fun h ↦
    hv (funext fun j ↦ congrFun h (Sum.inl j))
  have hrank := (rank_lt_card_iff_exists_mulVec_eq_zero A).2 ⟨_, hne, hker⟩
  exact
    X.exists_vecMul_eq_zero_and_eq_zero_and_dotProduct_self_star_eq_one_of_rank_fromCols_lt_card
      Y (hrank.trans_le (by simpa only [Fintype.card_sum] using hcard))

end Matrix
