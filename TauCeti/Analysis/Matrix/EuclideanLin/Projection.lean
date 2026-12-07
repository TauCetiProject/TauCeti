/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# The orthogonal projector onto the column space of a matrix

For a rectangular matrix `B` over `ℝ` or `ℂ` (any `RCLike` field), the orthogonal projector onto
the span of the columns of `B` in Euclidean space is a star projection `P` (self-adjoint and
idempotent) with `P * B = B`, and it factors through `B` as `P = B * M`.

## Main results

* `Matrix.rangeProj`: the orthogonal projector onto a matrix’s column space, with
  `Matrix.toEuclideanLin_rangeProj` giving its operator and
  `IsStarProjection.eq_rangeProj_iff` characterizing it by its range.
* `Matrix.exists_rangeProj_eq_mul`: the column-space projector factors through the matrix.
-/

public section

namespace Matrix

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]

variable [DecidableEq n] [DecidableEq m]

/-- The orthogonal projector onto the range of `Y`, as a matrix. -/
noncomputable def rangeProj (Y : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm
    (LinearMap.range (toEuclideanLin Y)).starProjection

/-- The operator of `rangeProj Y` is the orthogonal projection onto the range of `Y`. -/
@[simp]
theorem toEuclideanLin_rangeProj (Y : Matrix n m 𝕜) :
    toEuclideanLin (rangeProj Y) =
      ((LinearMap.range (toEuclideanLin Y)).starProjection : _ →ₗ[𝕜] _) := by
  simp only [rangeProj, ← coe_toEuclideanCLM_eq_toEuclideanLin, StarAlgEquiv.apply_symm_apply]

/-- The column-space projector is self-adjoint and idempotent. -/
@[simp]
theorem isStarProjection_rangeProj (Y : Matrix n m 𝕜) : IsStarProjection (rangeProj Y) := by
  exact isStarProjection_starProjection.map (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm

/-- Projection onto the column space fixes the original matrix. -/
@[simp]
theorem rangeProj_mul_self (Y : Matrix n m 𝕜) : rangeProj Y * Y = Y := by
  apply toEuclideanLin.injective
  simpa only [toLpLin_mul_same, toEuclideanLin_rangeProj,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap] using
    congrArg ContinuousLinearMap.toLinearMap
      (ContinuousLinearMap.starProjection_range_comp (toEuclideanLin Y).toContinuousLinearMap)

/-- A star projection is the column-space projector exactly when it has the same column space. -/
theorem _root_.IsStarProjection.eq_rangeProj_iff {P : Matrix n n 𝕜} (hP : IsStarProjection P)
    (Y : Matrix n m 𝕜) :
    P = rangeProj Y ↔ LinearMap.range (toEuclideanLin P) = LinearMap.range (toEuclideanLin Y) := by
  constructor
  · rintro rfl
    simp
  · intro h
    apply toEuclideanCLM.injective
    have hp := (isStarProjection_iff_eq_starProjection_range.1
      (hP.map (toEuclideanCLM (n := n) (𝕜 := 𝕜)))).2
    simp only [rangeProj, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.coe_toAlgEquiv]
    simpa only [coe_toEuclideanCLM_eq_toEuclideanLin, h] using hp

/-- The column-space projector factors through the original matrix. -/
theorem exists_rangeProj_eq_mul (B : Matrix n m 𝕜) :
    ∃ M : Matrix m n 𝕜, rangeProj B = B * M := by
  obtain ⟨M, hM⟩ := exists_mul_eq_of_range_le (L := B) (L' := rangeProj B) fun j ↦ by
    obtain ⟨v, hv⟩ := (rangeProj B).col_mem_range_mulVecLin j
    have hmem : toEuclideanLin (rangeProj B) (WithLp.toLp 2 v) ∈
        LinearMap.range (toEuclideanLin B) := by
      rw [toEuclideanLin_rangeProj]
      exact Submodule.starProjection_apply_mem _ _
    obtain ⟨w, hw⟩ := hmem
    refine ⟨WithLp.ofLp w, ?_⟩
    simpa only [ofLp_toLpLin, WithLp.ofLp_toLp, ← mulVecLin_apply, hv] using
      congrArg WithLp.ofLp hw
  exact ⟨M, hM.symm⟩

end Matrix
