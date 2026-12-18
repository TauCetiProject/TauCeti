/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Local injectivity of a projected exponential

Let `P` be a left inverse of `B`. Then the strict derivative of
`z ↦ P (exp (B z) - 1)` at zero is the identity. The local inverse
shows that zero is an isolated zero of this map.
-/

public section

open Filter Topology

namespace NormedSpace

variable {𝕂 R : Type*} [RCLike 𝕂] [NormedRing R] [NormedAlgebra 𝕂 R] [CompleteSpace R]

/-- The exponential has identity derivative at an argument that is equal to zero. -/
theorem hasStrictFDerivAt_exp_of_eq_zero {x : R} (hx : x = 0) :
    HasStrictFDerivAt exp (1 : R →L[𝕂] R) x := by
  rw [hx]
  exact hasStrictFDerivAt_exp_zero

/-- Projection by a left inverse detects the identity near zero in exponential coordinates. -/
theorem eventually_eq_zero_of_apply_exp_sub_one_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕂 E] [CompleteSpace E] {B : E →L[𝕂] R} {P : R →L[𝕂] E}
    (hl : Function.LeftInverse P B) :
    ∀ᶠ z in 𝓝 (0 : E), P (exp (B z) - 1) = 0 → z = 0 := by
  have hf := hasStrictFDerivAt_exp_of_eq_zero (𝕂 := 𝕂) (map_zero B)
  have hd := P.hasStrictFDerivAt.comp _ ((hf.comp _ B.hasStrictFDerivAt).sub_const 1)
  have hd' : HasStrictFDerivAt (fun z ↦ P (exp (B z) - 1))
      (ContinuousLinearEquiv.refl 𝕂 E : E →L[𝕂] E) 0 :=
    hd.congr_fderiv (by ext z; simp [hl z])
  filter_upwards [hd'.eventually_left_inverse] with z hz
  intro he
  rw [← hz, he]
  simpa using hd'.localInverse_apply_image

end NormedSpace
