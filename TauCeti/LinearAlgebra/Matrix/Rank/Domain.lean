/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Matrix rank over a domain and its fraction field

Passing to the total quotient ring preserves the rank of the column span, even
over a ring with zero divisors. For a domain, passage to the fraction field then
shows that transposition preserves rank with arbitrary index types.
This gives rank-nullity for the left kernel without a freeness assumption on the kernel.
-/

public section

open Module Submodule nonZeroDivisors

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R] {m n : Type*}

omit [IsDomain R] in
/-- Extending scalars to the total quotient ring preserves the extended rank of a
matrix. The index types may be infinite and the ring may have zero divisors. -/
theorem eRank_map_of_isFractionRing (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K]
    (A : Matrix m n R) : (A.map (algebraMap R K)).eRank = A.eRank := by
  let f := (Algebra.linearMap R K).compLeft m
  have hf : Function.Injective f := by
    intro v w h
    exact funext fun i ↦ IsFractionRing.injective R K (congrFun h i)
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
  have := isLocalizedModule_id R⁰ (m → K) K
  let S := f '' Set.range A.col
  let i : (m → K) →ₗ[R] (m → K) := LinearMap.id
  have hs : (span R S).localized' K R⁰ i = span K S := by
    rw [localized'_span]
    exact congrArg (span K) (Set.image_id S)
  have hr : Module.rank K ((span R S).localized' K R⁰ i) = Module.rank R (span R S) :=
    (IsFractionRing.rank_right_eq R K _).trans
      (IsLocalizedModule.rank_eq R⁰ le_rfl ((span R S).toLocalized' K R⁰ i))
  rw [hs] at hr
  exact congrArg Cardinal.toENat hr

omit [IsDomain R] in
/-- Passing to the total quotient ring also preserves the natural-number rank. -/
theorem rank_map_of_isFractionRing (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K]
    (A : Matrix m n R) : (A.map (algebraMap R K)).rank = A.rank := by
  rw [← eRank_toNat_eq_rank, eRank_map_of_isFractionRing, eRank_toNat_eq_rank]

/-- A nonzero outer product has rank one over a domain. Neither index type
has to be finite, and no entry has to be a unit. -/
theorem rank_vecMulVec_eq_one_of_ne_zero {w : m → R} {v : n → R}
    (hw : w ≠ 0) (hv : v ≠ 0) : (vecMulVec w v).rank = 1 := by
  rw [← finrank_span_range_col, ← rank_eq_one_iff_finrank_eq_one]
  have hsub : span R (Set.range (vecMulVec w v).col) ≤ R ∙ w := by
    refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact mem_span_singleton.mpr ⟨v j, funext fun i ↦ mul_comm (v j) (w i)⟩
  refine le_antisymm ((Submodule.rank_mono hsub).trans ?_) ?_
  · simpa using rank_span_le (R := R) ({w} : Set (m → R))
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    rw [Cardinal.one_le_iff_pos, rank_pos_iff_exists_ne_zero]
    refine ⟨⟨_, subset_span (Set.mem_range_self j)⟩, ?_⟩
    exact fun h ↦ mul_ne_zero hi hj (congrFun (congrArg Subtype.val h) i)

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
  rw [← eRank_map_of_isFractionRing (FractionRing R) Aᵀ, transpose_map,
    ← eRank_map_of_isFractionRing (FractionRing R) A]
  exact le_antisymm (eRank_transpose_le_of_field B) (eRank_transpose_le_of_field Bᵀ)

/-- A matrix over a domain and its transpose have the same natural-number rank.
In the infinite-rank case both sides are zero. -/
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

universe u

/-- Rank-nullity in natural numbers when the ambient rank is finite. In particular
this applies to submodules of finite free modules over a non-Noetherian domain,
where the submodule need not be finitely generated. -/
theorem Submodule.finrank_quotient_add_finrank_of_rank_lt_aleph0
    {R : Type*} [Ring R] [HasRankNullity.{u} R] {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (h : Module.rank R M < Cardinal.aleph0) :
    finrank R (M ⧸ N) + finrank R N = finrank R M := by
  have he := N.rank_quotient_add_rank
  obtain ⟨hq, hn⟩ := Cardinal.add_lt_aleph0_iff.mp (he.trans_lt h)
  unfold Module.finrank
  rw [← Cardinal.toNat_add hq hn, he]
