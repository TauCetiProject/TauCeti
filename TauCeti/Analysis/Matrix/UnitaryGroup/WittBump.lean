/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import TauCeti.LinearAlgebra.Matrix.Hermitian.FrameProjector
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.Hermitian.FrameProjector
import TauCeti.Analysis.Matrix.UnitaryGroup.LocalWitt

/-!
# Smooth Witt data with a bump function near a nondegenerate frame

Let `J` be a Hermitian matrix and `X` a frame (a matrix of column vectors) with invertible Gram
matrix `Xᴴ * J * X`. The local form of Witt's theorem gives a smooth family `k Y` of `J`-unitary
matrices that carries the span of `X` onto the span of `Y`, for `Y` near `X`. This file adds a
smooth function `γ` on all square matrices that inverts the Gram matrices of the frames near `X`,
and a bump function `σ` supported on the frames where both properties hold.

The frame `Y' = Matrix.frameProjectorWith γ J Y * X` has `γ` in the place of the inverse Gram
matrix, so it is smooth in `Y` everywhere. It agrees with the projection of `X` to the span of `Y`,
orthogonal for `J`, where `γ` inverts the Gram matrix of `Y`, in particular for `Y` near `X`. If
`σ Y' ≠ 0`, then `Y = k Y' * X * C` for some square matrix `C`.

## Main definitions

* `Matrix.IsWittBump`: the properties of `γ`, `k` and `σ`.

## Main results

* `Matrix.IsHermitian.exists_isWittBump`: `γ`, `k` and `σ` exist near a nondegenerate frame.
* `Matrix.IsWittBump.exists_eq_mul_mul_of_ne_zero`: if `σ Y' ≠ 0` for
  `Y' = frameProjectorWith γ J Y * X`, then `Y = k Y' * X * C`, and `C` carries the Gram matrix of
  `X` to that of `Y`.
* `Matrix.IsWittBump.eventually_bump_frameProjectorWith_mul_ne_zero`:
  `σ (frameProjectorWith γ J Y * X) ≠ 0` for the frames `Y` near `X`.

## Provenance

Adapted from `src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean): `New.Exchange.IsWittBump`,
`New.Exchange.exists_contDiff_witt_and_bump`, `New.Exchange.exists_contDiff_eventuallyEq_inv`,
`New.Exchange.exists_mul_mul_eq_and_gram_eq`,
`New.Exchange.IsWittBump.exists_mul_fromRows_mul_eq_of_ne_zero` and
`New.Exchange.IsWittBump.eventually_bump_frameProjection_ne_zero`. The source takes `σ` on finite
families of frames, and states the last two for the frame `(1, 0)` and a diagonal form of signs;
here `σ` is a function of one frame, and `X` and `J` are arbitrary.
-/

public section

open Filter Topology
open scoped Matrix.Norms.Frobenius Matrix ContDiff

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
  [DecidableEq m]

/-- *Smooth Witt data* near a frame `X` for a form `J`: a smooth function `γ` on square matrices, a
smooth family `k` of `J`-unitary matrices indexed by all frames, and a bump function `σ` on frames,
equal to `1` at `X`. For each frame `Y` with `σ Y ≠ 0`, the Gram matrix of `Y` is invertible with
inverse given by `γ`, and `Y` lies in the span of `k Y * X`. -/
structure IsWittBump (J : Matrix n n 𝕜) (X : Matrix n m 𝕜) (γ : Matrix m m 𝕜 → Matrix m m 𝕜)
    (k : Matrix n m 𝕜 → unitaryGroupOf J) (σ : Matrix n m 𝕜 → ℝ) : Prop where
  /-- `γ` is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ γ
  /-- The matrix of `k Y` is a smooth function of `Y`. -/
  contDiff_unitary : ContDiff ℝ ∞ fun Y ↦ ((k Y : GL n 𝕜) : Matrix n n 𝕜)
  /-- `σ` is smooth. -/
  contDiff_bump : ContDiff ℝ ∞ σ
  /-- `σ` has compact support. -/
  hasCompactSupport_bump : HasCompactSupport σ
  /-- `σ` is nonnegative. -/
  bump_nonneg (Y : Matrix n m 𝕜) : 0 ≤ σ Y
  /-- `σ` is `1` at `X`. -/
  bump_base : σ X = 1
  /-- Where `σ` does not vanish, the Gram matrix is invertible. -/
  isUnit_gram {Y : Matrix n m 𝕜} : σ Y ≠ 0 → IsUnit (Yᴴ * J * Y)
  /-- Where `σ` does not vanish, `γ` inverts the Gram matrix. -/
  inv_gram {Y : Matrix n m 𝕜} : σ Y ≠ 0 → γ (Yᴴ * J * Y) = (Yᴴ * J * Y)⁻¹
  /-- Where `σ` does not vanish, `Y` lies in the span of `k Y * X`. -/
  exists_eq_mul_mul {Y : Matrix n m 𝕜} : σ Y ≠ 0 →
    ∃ C : Matrix m m 𝕜, Y = ((k Y : GL n 𝕜) : Matrix n n 𝕜) * X * C

/-- Smooth Witt data exist near every frame with invertible Gram matrix for a Hermitian form. -/
theorem IsHermitian.exists_isWittBump {J : Matrix n n 𝕜} (hJ : J.IsHermitian)
    {X : Matrix n m 𝕜} (hX : IsUnit (Xᴴ * J * X)) :
    ∃ (γ : Matrix m m 𝕜 → Matrix m m 𝕜) (k : Matrix n m 𝕜 → unitaryGroupOf J)
      (σ : Matrix n m 𝕜 → ℝ), IsWittBump J X γ k σ := by
  obtain ⟨k, -, hk, hk_span⟩ := hJ.exists_contDiff_local_witt hX
  -- Inversion is smooth near the Gram matrix of `X`, so it agrees there with a smooth function.
  have h_inv : ContDiffOn ℝ ∞ (Ring.inverse : Matrix m m 𝕜 → Matrix m m 𝕜) {A | IsUnit A} :=
    fun A hA ↦ (contDiffAt_ringInverse ℝ hA.unit).contDiffWithinAt
  obtain ⟨γ, hγ, -, hγ_inv⟩ := h_inv.exists_contDiff_eventuallyEq_of_finiteDimensional
    (Units.isOpen.mem_nhds hX)
  have h_gram : Tendsto (fun Y : Matrix n m 𝕜 ↦ Yᴴ * J * Y) (𝓝 X) (𝓝 (Xᴴ * J * X)) :=
    (contDiff_frobenius_conjTranspose_mul_mul (k := 0) J).continuous.tendsto X
  obtain ⟨σ, hσ_supp, hσ_cpt, hσ, hσ_range, hσ_one⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (hk_span.and (h_gram.eventually (hγ_inv.and (Units.isOpen.mem_nhds hX))))
  have h_supp {Y : Matrix n m 𝕜} (hY : σ Y ≠ 0) := hσ_supp (subset_closure hY)
  exact ⟨γ, k, σ, hγ, hk, hσ, hσ_cpt, fun Y ↦ (hσ_range ⟨Y, rfl⟩).1, hσ_one,
    fun hY ↦ (h_supp hY).2.2,
    fun hY ↦ (h_supp hY).2.1.trans (nonsing_inv_eq_ringInverse _).symm, fun hY ↦ (h_supp hY).1⟩

namespace IsWittBump

variable {J : Matrix n n 𝕜} {X : Matrix n m 𝕜} {γ : Matrix m m 𝕜 → Matrix m m 𝕜}
  {k : Matrix n m 𝕜 → unitaryGroupOf J} {σ : Matrix n m 𝕜 → ℝ} (h : IsWittBump J X γ k σ)
include h

/-- `frameProjectorWith γ J X` fixes the frame `X`. -/
theorem frameProjectorWith_mul_frame : frameProjectorWith γ J X * X = X := by
  have hX : σ X ≠ 0 := by simp [h.bump_base]
  rw [frameProjectorWith_eq_frameProjector (h.inv_gram hX),
    frameProjector_mul_frame (h.isUnit_gram hX)]

/-- If `σ Y' ≠ 0` for the frame `Y' = frameProjectorWith γ J Y * X`, then
`Y = k Y' * X * C` for a square matrix `C` that carries the Gram matrix of `X` to that of `Y`. -/
theorem exists_eq_mul_mul_of_ne_zero {Y : Matrix n m 𝕜}
    (hY : σ (frameProjectorWith γ J Y * X) ≠ 0) :
    ∃ C : Matrix m m 𝕜,
      Y = ((k (frameProjectorWith γ J Y * X) : GL n 𝕜) : Matrix n n 𝕜) * X * C ∧
        Cᴴ * (Xᴴ * J * X) * C = Yᴴ * J * Y := by
  obtain ⟨C, hC⟩ := h.exists_eq_mul_mul hY
  -- The frame `frameProjectorWith γ J Y * X` is `Y * A` for a square matrix `A`, which is
  -- invertible because the Gram matrix of this frame is.
  set A := γ (Yᴴ * J * Y) * (Yᴴ * J * X)
  have h_mul : frameProjectorWith γ J Y * X = Y * A := by
    simp only [A, frameProjectorWith_def, Matrix.mul_assoc]
  have hA : IsUnit A.det := by
    have h_unit := (isUnit_iff_isUnit_det _).1 (h.isUnit_gram hY)
    rw [h_mul, ← Matrix.mul_assoc, det_mul] at h_unit
    exact isUnit_of_mul_isUnit_right h_unit
  have hYC : Y = ((k (frameProjectorWith γ J Y * X) : GL n 𝕜) : Matrix n n 𝕜) * X * (C * A⁻¹) := by
    rw [← Matrix.mul_assoc, ← hC, h_mul, mul_nonsing_inv_cancel_right _ _ hA]
  refine ⟨C * A⁻¹, hYC, ?_⟩
  conv_rhs => rw [hYC]
  simp only [conjTranspose_mul, Matrix.mul_assoc, unitaryGroupOf.conjTranspose_mul_mul_mul_cancel]

/-- The bump function does not vanish at the frames `frameProjectorWith γ J Y * X` for `Y` near
`X`. -/
theorem eventually_bump_frameProjectorWith_mul_ne_zero :
    ∀ᶠ Y in 𝓝 X, σ (frameProjectorWith γ J Y * X) ≠ 0 := by
  have h_cont : Continuous fun Y : Matrix n m 𝕜 ↦ σ (frameProjectorWith γ J Y * X) :=
    h.contDiff_bump.continuous.comp
      ((contDiff_frameProjectorWith h.contDiff_inv J).continuous.matrix_mul continuous_const)
  refine h_cont.continuousAt.eventually_ne ?_
  simp [h.frameProjectorWith_mul_frame, h.bump_base]

end IsWittBump

end Matrix
