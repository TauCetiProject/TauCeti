/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

/-!
# The convolution of Schwartz functions as an integral

For Schwartz functions `f` and `g` with values in complex normed spaces and a continuous bilinear
map `B`:

* `SchwartzMap.coe_convolution`: the convolution of `f` and `g` as Schwartz functions is their
  convolution as functions.
* `SchwartzMap.integral_convolution`: the integral of the convolution is `B (∫ f) (∫ g)`.
-/

public section

open ContinuousLinearMap MeasureTheory
open scoped Convolution SchwartzMap

namespace SchwartzMap

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F₁]
  [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃]
  [NormedSpace ℂ F₃]

/-- The convolution of Schwartz functions is the convolution of functions. It is
`SchwartzMap.convolution_apply` without completeness of the target space: if that space is not
complete, both sides are `0`. The spaces of values of `f` and `g` have to be complete, since
otherwise only the left side is `0` in general. -/
@[simp]
theorem coe_convolution [CompleteSpace F₁] [CompleteSpace F₂] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) : ⇑(convolution B f g) = f ⋆[B] g := by
  funext x
  by_cases hF : CompleteSpace F₃
  · exact convolution_apply _ f g x
  · simp [convolution_eq_zero_of_not_completeSpace_target _ hF, MeasureTheory.convolution_def,
      integral_of_not_completeSpace hF]

/-- **The integral of a convolution of Schwartz functions.** For a continuous bilinear map `B`, it
is `B (∫ f) (∫ g)`. Only the target space has to be complete: if one of the other two spaces is not
complete, both sides are `0`. -/
theorem integral_convolution [CompleteSpace F₃] (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : 𝓢(E, F₁))
    (g : 𝓢(E, F₂)) :
    ∫ x, convolution B f g x = B (∫ x, f x) (∫ x, g x) := by
  by_cases h₁ : CompleteSpace F₁
  swap
  · simp [convolution_eq_zero_of_not_completeSpace_left B h₁, integral_of_not_completeSpace h₁]
  by_cases h₂ : CompleteSpace F₂
  swap
  · simp [convolution_eq_zero_of_not_completeSpace_right B h₂, integral_of_not_completeSpace h₂]
  simp only [convolution_apply]
  exact MeasureTheory.integral_convolution B f.integrable g.integrable

end SchwartzMap
