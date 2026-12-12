/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ContDiff
public import TauCeti.LinearAlgebra.Matrix.Hermitian.FrameProjector
import TauCeti.Algebra.Ring.Invertible

/-!
# Smooth dependence of the Hermitian frame projector

The Gram-inverse formula is real-analytic on the open locus where the Gram matrix is invertible.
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

end Matrix
