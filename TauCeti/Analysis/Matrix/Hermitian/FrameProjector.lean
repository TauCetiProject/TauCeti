/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ContDiff
public import TauCeti.LinearAlgebra.Matrix.Hermitian.FrameProjector

/-!
# Smooth dependence of the Hermitian frame projector

The Gram-inverse formula is real-analytic on the open locus where the Gram matrix is invertible.

The modified Gram projection `Matrix.gramProjection γ J X Y`, which has a smooth function `γ` in the
place of the inversion of the Gram matrix, is smooth in `Y` everywhere.

## Provenance

`Matrix.contDiff_gramProjection` is adapted from `New.Exchange.contDiff_frameProjection` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which is the case of a diagonal form of signs and the frame `(1, 0)`.
-/

public section

open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace Matrix

/-- The frame projector is real-analytic (smooth of order `ω`) at frames with invertible Gram
matrix, in the Frobenius norms. -/
theorem contDiffAt_frameProjector {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {J : Matrix n n 𝕜} {X : Matrix n m 𝕜}
    (hX : IsUnit (Xᴴ * J * X)) : ContDiffAt ℝ ω (frameProjector J) X := by
  have hinv : ContDiffAt ℝ ω (fun Y : Matrix n m 𝕜 ↦ (Yᴴ * J * Y)⁻¹) X := by
    simp only [nonsing_inv_eq_ringInverse]
    have hinvAt : ContDiffAt ℝ ω Ring.inverse (Xᴴ * J * X) := by
      simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse ℝ hX.unit
    exact hinvAt.comp (f := fun Y ↦ Yᴴ * J * Y) X
      (contDiff_frobenius_conjTranspose_mul_mul J).contDiffAt
  have h := contDiff_frobenius_mul.contDiffAt.comp X (contDiffAt_id.prodMk
    (contDiff_frobenius_mul.contDiffAt.comp X
      (hinv.prodMk (contDiff_frobenius_conjTranspose_mul J).contDiffAt)))
  simpa only [Function.comp_def, id_eq, ← frameProjector_def] using h

/-- If `γ` is smooth, then the modified Gram projection `gramProjection γ J X Y` is a smooth
function of the frame `Y`, for the Frobenius norms. No Gram matrix has to be invertible. -/
theorem contDiff_gramProjection {𝕜 : Type*} [RCLike 𝕜] {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] {r : ℕ∞ω} {γ : Matrix m m 𝕜 → Matrix m m 𝕜} (hγ : ContDiff ℝ r γ)
    (J : Matrix n n 𝕜) (X : Matrix n p 𝕜) :
    ContDiff ℝ r (gramProjection γ J X : Matrix n m 𝕜 → Matrix n p 𝕜) := by
  have h₁ := hγ.comp (contDiff_frobenius_conjTranspose_mul_mul (m := m) J)
  have h₂ : ContDiff ℝ r fun Y : Matrix n m 𝕜 ↦ Yᴴ * J * X :=
    contDiff_frobenius_mul.comp
      ((contDiff_frobenius_conjTranspose_mul J).prodMk contDiff_const)
  have h := contDiff_frobenius_mul.comp
    (contDiff_id.prodMk (contDiff_frobenius_mul.comp (h₁.prodMk h₂)))
  simpa only [Function.comp_def, id_eq, ← gramProjection_def] using h

end Matrix
