/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative of the norm of a curve within a set

Away from the origin, the norm of a curve `f` in a real inner product space has derivative
`⟪f a, f'⟫ / ‖f a‖` within any set (`HasDerivWithinAt.norm`), the component of the velocity `f'`
along the unit vector `‖f a‖⁻¹ f a`. This is the within-a-set form of `HasDerivAt.norm` in
`TauCeti.Analysis.Calculus.FDeriv.Norm`.
-/

public section

open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Away from the origin, the norm of a curve `f` in a real inner product space has derivative
`⟪f a, f'⟫ / ‖f a‖` within `s` at `a`, the component of the velocity `f'` along the unit vector
`‖f a‖⁻¹ f a`. -/
theorem HasDerivWithinAt.norm {f : ℝ → F} {f' : F} {s : Set ℝ} {a : ℝ}
    (hf : HasDerivWithinAt f f' s a) (h0 : f a ≠ 0) :
    HasDerivWithinAt (fun t ↦ ‖f t‖) (⟪f a, f'⟫ / ‖f a‖) s a := by
  have h := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero' ℝ)] using h
