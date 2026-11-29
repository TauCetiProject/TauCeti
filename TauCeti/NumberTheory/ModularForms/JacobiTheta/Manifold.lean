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
every real number `r` (being constant at `r = 0` and identically `0` for `r < 0`). -/
theorem mdifferentiable_jacobiTheta_ofReal_mul (r : ℝ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ jacobiTheta ((r : ℂ) * (z : ℂ))) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hzero : (fun z : ℍ ↦ jacobiTheta ((r : ℂ) * (z : ℂ))) = fun _ ↦ 0 := by
      ext z
      refine tsum_eq_zero_of_not_summable fun hs ↦ ?_
      have h1 : ∀ n : ℤ, 1 ≤ ‖cexp (π * I * (n : ℂ) ^ 2 * ((r : ℂ) * (z : ℂ)))‖ := fun n ↦ by
        rw [Complex.norm_exp]
        refine Real.one_le_exp ?_
        have hre : (π * I * (n : ℂ) ^ 2 * ((r : ℂ) * (z : ℂ))).re =
            -(π * (n : ℝ) ^ 2 * r * z.im) := by
          have hcast : π * I * (n : ℂ) ^ 2 * ((r : ℂ) * (z : ℂ)) =
              ((π * (n : ℝ) ^ 2 * r : ℝ) : ℂ) * (I * (z : ℂ)) := by
            push_cast
            ring
          rw [hcast, Complex.re_ofReal_mul, Complex.mul_re]
          simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, UpperHalfPlane.coe_im]
          ring
        rw [hre, Left.nonneg_neg_iff]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg Real.pi_pos.le (sq_nonneg _)) hr_neg.le)
          z.im_pos.le
      have hge : 1 ≤ (0 : ℝ) := by
        simpa using ge_of_tendsto hs.tendsto_cofinite_zero.norm (Filter.Eventually.of_forall h1)
      norm_num at hge
    rw [hzero]
    exact mdifferentiable_const
  · simpa using mdifferentiable_const (c := jacobiTheta 0)
  · intro z
    have hr_im : 0 < ((r : ℂ) * (z : ℂ)).im := by
      simpa using mul_pos hr_pos z.im_pos
    have hmul : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ (r : ℂ) * (w : ℂ)) z :=
      ((differentiableAt_id : DifferentiableAt ℂ id (z : ℂ)).const_mul
        (r : ℂ)).mdifferentiableAt.comp z (UpperHalfPlane.mdifferentiable_coe z)
    exact (differentiableAt_jacobiTheta hr_im).mdifferentiableAt.comp z hmul

end TauCeti
