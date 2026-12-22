/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic

/-!
# Signed shifts along a framed geodesic

Conjugating a dilation by a frame adds its signed shift to the unit-speed parameter of the
corresponding geodesic line (`conj_dilation_smul_geodesicLine`). The resulting projective
transformation determines the shift (`conj_dilation_injective`).
-/

public section

open Matrix.SpecialLinearGroup (dilation)
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- Conjugating a dilation by `p` shifts the signed arclength parameter on `geodesicLine p`. -/
theorem conj_dilation_smul_geodesicLine (p : PSL(2, ℝ)) (s t : ℝ) :
    (p * ↑(dilation s) * p⁻¹) • geodesicLine p t = geodesicLine p (s + t) := by
  rw [smul_geodesicLine, inv_mul_cancel_right, geodesicLine_mul_dilation]

/-- The conjugated dilation in a given frame determines its signed shift. -/
theorem conj_dilation_injective (p : PSL(2, ℝ)) :
    Function.Injective fun s : ℝ ↦ p * ↑(dilation s) * p⁻¹ := by
  intro s t h
  apply geodesicLine_injective p
  simpa only [conj_dilation_smul_geodesicLine, add_zero] using
    congrArg (fun g : PSL(2, ℝ) ↦ g • geodesicLine p 0) h

end TauCeti.UpperHalfPlane
