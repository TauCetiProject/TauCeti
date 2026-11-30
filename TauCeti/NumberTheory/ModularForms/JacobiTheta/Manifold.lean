/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Manifold differentiability of scaled Jacobi theta functions

Complements `Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold` with manifold
holomorphy of `z ↦ jacobiTheta ((r : ℂ) * (z : ℂ))` on the upper half-plane `ℍ` for every real
number `r`.

## Main results

* `TauCeti.mdifferentiable_jacobiTheta_ofReal_mul`: `z ↦ jacobiTheta ((r : ℂ) * (z : ℂ))` is
  holomorphic on `ℍ` for every `r : ℝ`.
-/

public section

open Complex
open scoped Manifold Real UpperHalfPlane

namespace TauCeti

/-- The scaled theta function `z ↦ jacobiTheta ((r : ℂ) * (z : ℂ))` is holomorphic on `ℍ` for
every real number `r` (identically `0` for `r ≤ 0`). -/
theorem mdifferentiable_jacobiTheta_ofReal_mul (r : ℝ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ jacobiTheta ((r : ℂ) * (z : ℂ))) := by
  rcases le_or_gt r 0 with hr | hr_pos
  · have hzero : (fun z : ℍ ↦ jacobiTheta ((r : ℂ) * (z : ℂ))) = fun _ ↦ 0 := by
      ext z
      rw [jacobiTheta_eq_jacobiTheta₂]
      exact jacobiTheta₂_undef 0 (by simpa using mul_nonpos_of_nonpos_of_nonneg hr z.im_pos.le)
    rw [hzero]
    exact mdifferentiable_const
  · intro z
    have hr_im : 0 < ((r : ℂ) * (z : ℂ)).im := by
      simpa using mul_pos hr_pos z.im_pos
    have hmul : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ (r : ℂ) * (w : ℂ)) z :=
      ((differentiableAt_id : DifferentiableAt ℂ id (z : ℂ)).const_mul
        (r : ℂ)).mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
    exact (differentiableAt_jacobiTheta hr_im).mdifferentiableAt.comp z hmul

end TauCeti
