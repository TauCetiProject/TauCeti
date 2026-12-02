/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Complex.Module

/-!
# Complex-linear lifts of real-linear maps out of `ℂ`

`ContinuousLinearMap.exists_restrictScalars_eq_iff_map_I` characterizes when a real-linear map
out of `ℂ` has a continuous complex-linear lift, using the algebraic criterion
`LinearMap.exists_restrictScalars_eq_iff_map_I`.
Applied to `fderiv ℝ f x` for a real-differentiable function in a complex coordinate, this
expresses the pointwise Cauchy–Riemann test for complex linearity of the differential.
-/

public section

namespace ContinuousLinearMap

open _root_.Complex (I)

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Module ℂ E]
  [LinearMap.CompatibleSMul ℂ E ℝ ℂ] [TopologicalSpace E]

/-- A continuous real-linear map out of `ℂ` is the restriction of a continuous complex-linear
map exactly when it sends `I` to `I • ℓ 1`. -/
theorem exists_restrictScalars_eq_iff_map_I (ℓ : ℂ →L[ℝ] E) :
    (∃ L : ℂ →L[ℂ] E, L.restrictScalars ℝ = ℓ) ↔ ℓ I = I • ℓ 1 := by
  have hℓ : (∃ L : ℂ →ₗ[ℂ] E, L.restrictScalars ℝ = ℓ.toLinearMap) ↔
      ℓ I = I • ℓ 1 := by
    simpa only [coe_coe] using ℓ.toLinearMap.exists_restrictScalars_eq_iff_map_I
  rw [← hℓ]
  constructor
  · rintro ⟨L, h⟩
    exact ⟨L.toLinearMap, (coe_restrictScalars (R := ℝ) L).symm.trans (congrArg toLinearMap h)⟩
  · rintro ⟨L, h⟩
    have hL (z : ℂ) : L z = ℓ z :=
      (LinearMap.restrictScalars_apply ℝ L z).symm.trans (LinearMap.congr_fun h z)
    exact ⟨⟨L, ℓ.continuous.congr fun z ↦ (hL z).symm⟩, ext hL⟩

end ContinuousLinearMap
