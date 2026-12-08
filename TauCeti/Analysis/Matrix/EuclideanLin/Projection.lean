/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# The orthogonal projector onto the column space of a matrix

For a rectangular matrix `B` over `ℝ` or `ℂ` (any `RCLike` field), the orthogonal projector
`Matrix.rangeProj B` onto the span of the columns of `B` in Euclidean space is a star projection
(self-adjoint and idempotent) with `rangeProj B * B = B` and `B * rangeProj Bᴴ = B`, and it
factors through `B` as `rangeProj B = B * M`. A matrix `E` annihilates `rangeProj B` from the
left exactly when it annihilates `B`.

## Main definitions

* `Matrix.rangeProj B`: the matrix of the orthogonal projection of Euclidean space onto the range
  of `Matrix.toEuclideanLin B`.

## Main results

* `Matrix.toEuclideanLin_rangeProj`: the operator of `rangeProj B` is the orthogonal projection
  onto the range of `B`.
* `Matrix.isStarProjection_rangeProj`: `rangeProj B` is a star projection.
* `Matrix.rangeProj_mul_self`: `rangeProj B * B = B`.
* `Matrix.exists_rangeProj_eq_mul`: `rangeProj B = B * M` for some `M`.
* `Matrix.mul_rangeProj_conjTranspose`: `B * rangeProj Bᴴ = B`.
* `Matrix.mul_rangeProj_eq_zero_iff`: `E * rangeProj B = 0 ↔ E * B = 0`.
* `Matrix.exists_isStarProjection_mul_eq_self_and_eq_mul`: the column-space projector of `B`, a
  star projection `P` with `P * B = B` and `P = B * M` for some `M`.
-/

public section

namespace Matrix

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]

section RangeProj

variable [DecidableEq n] [DecidableEq m]

/-- The orthogonal projector onto the column space of `B`: the matrix of the orthogonal projection
of `EuclideanSpace 𝕜 n` onto the range of `Matrix.toEuclideanLin B`. It is defined for every
matrix, with no rank hypothesis. -/
noncomputable def rangeProj (B : Matrix n m 𝕜) : Matrix n n 𝕜 :=
  (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm (LinearMap.range (toEuclideanLin B)).starProjection

/-- The operator of `rangeProj B` is the orthogonal projection onto the range of `B`. -/
theorem toEuclideanLin_rangeProj (B : Matrix n m 𝕜) :
    toEuclideanLin (rangeProj B) =
      ((LinearMap.range (toEuclideanLin B)).starProjection :
        EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, rangeProj, StarAlgEquiv.apply_symm_apply]

/-- The column-space projector `rangeProj B` is a star projection: self-adjoint and idempotent. -/
theorem isStarProjection_rangeProj (B : Matrix n m 𝕜) : IsStarProjection (rangeProj B) :=
  isStarProjection_starProjection.map toEuclideanCLM.symm

/-- The column-space projector is Hermitian. -/
@[simp]
theorem conjTranspose_rangeProj (B : Matrix n m 𝕜) : (rangeProj B)ᴴ = rangeProj B :=
  (isStarProjection_rangeProj B).isSelfAdjoint

/-- The column-space projector is idempotent. -/
@[simp]
theorem rangeProj_mul_rangeProj (B : Matrix n m 𝕜) : rangeProj B * rangeProj B = rangeProj B :=
  (isStarProjection_rangeProj B).isIdempotentElem

/-- The column-space projector of `B` fixes `B`. -/
@[simp]
theorem rangeProj_mul_self (B : Matrix n m 𝕜) : rangeProj B * B = B := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  rw [toLpLin_mul_same, toEuclideanLin_rangeProj, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe,
    Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self _ v)]

/-- The column-space projector of `B` factors through `B`: `rangeProj B = B * M` for some `M`,
the matrix of a linear section of `B` over its range `K` composed with the orthogonal projection
onto `K`. -/
theorem exists_rangeProj_eq_mul (B : Matrix n m 𝕜) : ∃ M : Matrix m n 𝕜, rangeProj B = B * M := by
  set f := toEuclideanLin B
  set K : Submodule 𝕜 (EuclideanSpace 𝕜 n) := LinearMap.range f
  -- A linear section `s` of `f` over its range `K`.
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨toEuclideanLin.symm (s ∘ₗ K.orthogonalProjectionOnto.toLinearMap),
    toEuclideanLin.injective (LinearMap.ext fun v => ?_)⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hs (K.orthogonalProjectionOnto v))
  rw [toLpLin_mul_same, toEuclideanLin_rangeProj, LinearEquiv.apply_symm_apply]
  simpa using h.symm

/-- The column-space projector of `Bᴴ`, the projector onto the row space of `B`, fixes `B` from
the right. -/
@[simp]
theorem mul_rangeProj_conjTranspose (B : Matrix n m 𝕜) : B * rangeProj Bᴴ = B := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_rangeProj] using
    congrArg conjTranspose (rangeProj_mul_self Bᴴ)

/-- A matrix annihilates the column-space projector of `B` from the left exactly when it
annihilates `B`. -/
theorem mul_rangeProj_eq_zero_iff {p : Type*} (E : Matrix p n 𝕜)
    (B : Matrix n m 𝕜) : E * rangeProj B = 0 ↔ E * B = 0 := by
  refine ⟨fun h ↦ by rw [← rangeProj_mul_self B, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_rangeProj_eq_mul B
  rw [hM, ← Matrix.mul_assoc, h, Matrix.zero_mul]

end RangeProj

/-- **The orthogonal projector onto the column space of `B`**: a star projection `P` with
`P * B = B` and `P = B * M` for some `M`. It is `Matrix.rangeProj B`
(`Matrix.exists_rangeProj_eq_mul`). -/
theorem exists_isStarProjection_mul_eq_self_and_eq_mul (B : Matrix n m 𝕜) :
    ∃ P : Matrix n n 𝕜, ∃ M : Matrix m n 𝕜, IsStarProjection P ∧ P * B = B ∧ P = B * M := by
  classical
  obtain ⟨M, hM⟩ := exists_rangeProj_eq_mul B
  exact ⟨rangeProj B, M, isStarProjection_rangeProj B, rangeProj_mul_self B, hM⟩

end Matrix
