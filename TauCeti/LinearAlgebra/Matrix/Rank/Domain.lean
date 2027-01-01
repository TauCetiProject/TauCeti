/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.Algebra.Module.LocalizedModule.Saturation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix rank over a domain and its fraction field

Localizing at non-zero-divisors preserves the rank of the column span, even over
a ring with zero divisors. For a domain, passage to the fraction field then
shows that transposition preserves rank with arbitrary index types.
This gives rank-nullity for the left kernel without a freeness assumption on the kernel.
-/

public section

open Module Submodule nonZeroDivisors

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R] {m n : Type*}

omit [IsDomain R] in
/-- Localization at non-zero-divisors preserves the extended rank of a matrix.
The index types may be infinite and the ring may have zero divisors. -/
theorem eRank_map_of_isLocalization (K : Type*) [CommRing K] [Algebra R K]
    (p : Submonoid R) [IsLocalization p K] (hp : p ≤ R⁰)
    (A : Matrix m n R) : (A.map (algebraMap R K)).eRank = A.eRank := by
  let f := (Algebra.linearMap R K).compLeft m
  have hf : Function.Injective f := by
    intro v w h
    exact funext fun i ↦ IsLocalization.injective K hp (congrFun h i)
  have hc : (A.map (algebraMap R K)).col = f ∘ A.col := by
    funext j i
    rw [col_map, Function.comp_apply, Function.comp_apply]
    exact (LinearMap.compLeft_apply (Algebra.linearMap R K) m (A.col j) i).symm
  have he := congrArg Cardinal.toENat
    (Submodule.equivMapOfInjective f hf (span R (Set.range A.col))).lift_rank_eq
  simp only [Cardinal.toENat_lift] at he
  rw [Submodule.map_span] at he
  unfold eRank cRank
  rw [hc, Set.range_comp, he]
  -- The K-span in the localized ambient space is the localization of the R-span.
  have := isLocalizedModule_id p (m → K) K
  let S := f '' Set.range A.col
  let i : (m → K) →ₗ[R] (m → K) := LinearMap.id
  have hs : (span R S).localized' K p i = span K S := by
    rw [localized'_span]
    exact congrArg (span K) (Set.image_id S)
  have hr := congrArg Cardinal.toENat (Submodule.lift_rank_localized' K hp i (span R S))
  rw [hs] at hr
  simpa only [Cardinal.toENat_lift] using hr

omit [IsDomain R] in
/-- Localization at non-zero-divisors also preserves the natural-number rank. -/
theorem rank_map_of_isLocalization (K : Type*) [CommRing K] [Algebra R K]
    (p : Submonoid R) [IsLocalization p K] (hp : p ≤ R⁰)
    (A : Matrix m n R) : (A.map (algebraMap R K)).rank = A.rank := by
  rw [← eRank_toNat_eq_rank, eRank_map_of_isLocalization K p hp, eRank_toNat_eq_rank]

/-- A nonzero outer product has rank one over a domain. Neither index type
has to be finite, and no entry has to be a unit. -/
theorem rank_vecMulVec_eq_one_of_ne_zero {w : m → R} {v : n → R}
    (hw : w ≠ 0) (hv : v ≠ 0) : (vecMulVec w v).rank = 1 := by
  rw [← finrank_span_range_col, ← rank_eq_one_iff_finrank_eq_one]
  refine le_antisymm ?_ ?_
  · have h := cRank_sum_vecMulVec_le {()} (fun _ ↦ w) (fun _ ↦ v)
    rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at h
    exact h
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp (col_injective.ne (vecMulVec_ne_zero hw hv))
    rw [Cardinal.one_le_iff_pos, rank_pos_iff_exists_ne_zero]
    refine ⟨⟨_, subset_span (Set.mem_range_self j)⟩, ?_⟩
    exact fun h ↦ hj (congrArg Subtype.val h)

/-- Evaluating functionals on the columns produces all rows. When the column space
has finite dimension, its dual therefore bounds the dimension of the row space. -/
private theorem eRank_transpose_le_of_field {K : Type*} [Field K] (A : Matrix m n K) :
    Aᵀ.eRank ≤ A.eRank := by
  by_cases h : A.eRank = ⊤
  · exact h.symm ▸ le_top
  let V := span K (Set.range A.col)
  have : Module.Finite K V :=
    Module.rank_lt_aleph0_iff.mp (Cardinal.toENat_lt_top.mp (lt_top_iff_ne_top.mpr h))
  let c (j : n) : V := ⟨A.col j, subset_span (Set.mem_range_self j)⟩
  let f : Dual K V →ₗ[K] (n → K) := LinearMap.pi fun j ↦ Dual.eval K V (c j)
  have hrow : span K (Set.range Aᵀ.col) ≤ LinearMap.range f := by
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(LinearMap.proj i).comp V.subtype, rfl⟩
  calc
    Aᵀ.eRank ≤ (Module.rank K (LinearMap.range f)).toENat :=
      Cardinal.toENat.monotone (Submodule.rank_mono hrow)
    _ ≤ (Module.rank K (Dual K V)).toENat := by
      simpa using! Cardinal.toENat.monotone (lift_rank_range_le f)
    _ = A.eRank := by rw [dual_rank_eq, Cardinal.toENat_lift]; rfl

/-- The extended rank of a matrix over a domain is invariant under transposition,
even when both index types are infinite. -/
@[simp]
theorem eRank_transpose (A : Matrix m n R) : Aᵀ.eRank = A.eRank := by
  let B := A.map (algebraMap R (FractionRing R))
  rw [← eRank_map_of_isLocalization (FractionRing R) R⁰ le_rfl Aᵀ, transpose_map,
    ← eRank_map_of_isLocalization (FractionRing R) R⁰ le_rfl A]
  exact le_antisymm (eRank_transpose_le_of_field B) (eRank_transpose_le_of_field Bᵀ)

/-- A matrix over a domain and its transpose have the same natural-number rank.
In the infinite-rank case both sides are zero. -/
@[simp]
theorem rank_transpose_of_isDomain (A : Matrix m n R) : Aᵀ.rank = A.rank := by
  rw [← eRank_toNat_eq_rank, eRank_transpose, eRank_toNat_eq_rank]

/-- For a matrix with finitely many rows over a domain, the rank of the left kernel
is the number of rows minus the matrix rank. -/
theorem finrank_ker_vecMulLinear [Fintype m] (A : Matrix m n R) :
    finrank R (LinearMap.ker A.vecMulLinear) = Fintype.card m - A.rank := by
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [← mulVecLin_transpose, finrank_range_mulVecLin, rank_transpose_of_isDomain,
    mulVecLin_transpose, finrank_fintype_fun_eq_card] at h
  omega

end Matrix
