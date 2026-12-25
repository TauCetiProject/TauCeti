/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Matrix rank over a domain and its fraction field

Passing to the fraction field preserves the rank of the column span. Consequently
transposition preserves rank over a domain when both index types are finite.
This gives rank-nullity for the left kernel without a freeness assumption on the kernel.
-/

public section

open Module Submodule

namespace Matrix

variable {R : Type*} [CommRing R] [IsDomain R] {m n : Type*}

/-- Extending scalars to the fraction field preserves the rank of a matrix.
The index types can be infinite. -/
theorem rank_map_of_isFractionRing (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (A : Matrix m n R) : (A.map (algebraMap R K)).rank = A.rank := by
  let f := (Algebra.linearMap R K).compLeft m
  have hf : Function.Injective f := by
    intro v w h
    exact funext fun i ↦ IsFractionRing.injective R K (congrFun h i)
  have hc : (A.map (algebraMap R K)).col = f ∘ A.col := by
    funext j i
    rw [col_map, Function.comp_apply, Function.comp_apply]
    exact (LinearMap.compLeft_apply (Algebra.linearMap R K) m (A.col j) i).symm
  have he := (Submodule.equivMapOfInjective f hf (span R (Set.range A.col))).finrank_eq
  rw [Submodule.map_span] at he
  rw [← finrank_span_range_col, ← finrank_span_range_col, hc, Set.range_comp, he]
  rw [← span_span_of_tower R K (f '' Set.range A.col)]
  exact finrank_span_eq_finrank_of_linearIndepOn _ fun _ _ ↦
    (LinearIndependent.iff_fractionRing R K).mp

/-- A finite matrix over an integral domain and its transpose have equal rank. -/
theorem rank_transpose_of_isDomain [Finite m] [Finite n] (A : Matrix m n R) :
    Aᵀ.rank = A.rank := by
  rw [← rank_map_of_isFractionRing (FractionRing R) Aᵀ, transpose_map, rank_transpose,
    rank_map_of_isFractionRing]

/-- The rank of the left kernel of a finite matrix over an integral domain is the number
of rows minus the matrix rank. -/
theorem finrank_ker_vecMulLinear [Fintype m] [Finite n] (A : Matrix m n R) :
    finrank R (LinearMap.ker A.vecMulLinear) = Fintype.card m - A.rank := by
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [← mulVecLin_transpose, finrank_range_mulVecLin, rank_transpose_of_isDomain,
    mulVecLin_transpose, finrank_fintype_fun_eq_card] at h
  omega

end Matrix
