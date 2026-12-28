/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# Convolutions with complex-valued Schwartz functions

`SchwartzMap.convolution_left_comm`: `f ⋆ (g ⋆ h) = g ⋆ (f ⋆ h)` for complex-valued Schwartz
functions `f` and `g` and a Schwartz function `h` with values in a complex normed space.
-/

public section

open ContinuousLinearMap
open scoped SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Convolutions with scalar Schwartz functions commute**: `f ⋆ (g ⋆ h) = g ⋆ (f ⋆ h)` for
complex-valued `f` and `g`. -/
theorem convolution_left_comm (f g : 𝓢(E, ℂ)) (h : 𝓢(E, F)) :
    convolution (lsmul ℂ ℂ) f (convolution (lsmul ℂ ℂ) g h) =
      convolution (lsmul ℂ ℂ) g (convolution (lsmul ℂ ℂ) f h) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [convolution_eq_zero_of_not_completeSpace_target _ hF]
  refine (FourierTransform.fourierCLE ℂ 𝓢(E, F)).injective (SchwartzMap.ext fun ξ ↦ ?_)
  simp only [FourierTransform.fourierCLE_apply, fourier_convolution, pairing_apply_apply,
    lsmul_apply]
  exact smul_comm _ _ _

end SchwartzMap
