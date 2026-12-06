/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection

/-!
# The orthogonal projector onto the column space of a matrix

For a rectangular matrix `B` over `ℝ` or `ℂ` (any `RCLike` field), the orthogonal projector onto
the span of the columns of `B` in Euclidean space is a star projection `P` (self-adjoint and
idempotent) with `P * B = B`, and it factors through `B` as `P = B * M`.

## Main results

* `Matrix.rangeProj`: the orthogonal projector onto a matrix’s column space, with
  `Matrix.toEuclideanLin_rangeProj` giving its operator and
  `IsStarProjection.eq_rangeProj_iff` characterizing it by its range.
* `Matrix.measurable_rangeProj`: measurability even when the rank varies, for residuals
  of randomized matrix approximations.
* `Matrix.exists_isStarProjection_mul_eq_self_and_eq_mul`: the column-space projector of `B`, a
  star projection `P` with `P * B = B` and `P = B * M` for some `M`.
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
theorem isStarProjection_rangeProj (Y : Matrix n m 𝕜) : IsStarProjection (rangeProj Y) := by
  exact isStarProjection_starProjection.map (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm

/-- Projection onto the column space fixes the original matrix. -/
@[simp]
theorem rangeProj_mul_self (Y : Matrix n m 𝕜) : rangeProj Y * Y = Y := by
  apply toEuclideanLin.injective
  ext v
  simp [toLpLin_mul_same, Submodule.starProjection_eq_self_iff.2
    (LinearMap.mem_range_self (toEuclideanLin Y) v)]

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

/-- The range projector is measurable, including across changes in rank. -/
@[fun_prop]
theorem measurable_rangeProj [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (rangeProj : Matrix n m 𝕜 → Matrix n n 𝕜) := by
  borelize (EuclideanSpace 𝕜 n)
  have h : Measurable fun Y : Matrix n m 𝕜 ↦ (toEuclideanLin Y).toContinuousLinearMap :=
    ((toEuclideanLin (𝕜 := 𝕜) (m := n) (n := m)).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.continuous.measurable
  exact continuous_toEuclideanCLM_symm.measurable.comp h.starProjection_range

omit [DecidableEq n] [DecidableEq m] in
/-- **The orthogonal projector onto the column space of `B`**: a star projection `P` with
`P * B = B` and `P = B * M` for some `M`. It is the matrix of the orthogonal projection of
Euclidean space onto the range `K` of `B`, and `M` is the matrix of a linear section of `B` over
`K` composed with the orthogonal projection onto `K`. -/
theorem exists_isStarProjection_mul_eq_self_and_eq_mul (B : Matrix n m 𝕜) :
    ∃ P : Matrix n n 𝕜, ∃ M : Matrix m n 𝕜, IsStarProjection P ∧ P * B = B ∧ P = B * M := by
  classical
  set f := toEuclideanLin B
  set K : Submodule 𝕜 (EuclideanSpace 𝕜 n) := LinearMap.range f
  have hP : toEuclideanLin (rangeProj B) = K.starProjection := toEuclideanLin_rangeProj B
  -- A linear section `s` of `f` over its range `K`.
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨rangeProj B, toEuclideanLin.symm (s ∘ₗ K.orthogonalProjectionOnto.toLinearMap),
    isStarProjection_rangeProj B, rangeProj_mul_self B, toEuclideanLin.injective ?_⟩
  refine LinearMap.ext fun v => ?_
  have h := congrArg Subtype.val (LinearMap.congr_fun hs (K.orthogonalProjectionOnto v))
  rw [toLpLin_mul_same, hP, LinearEquiv.apply_symm_apply]
  simpa using h.symm

end Matrix
