/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Conformal

/-!
# Complex-linear lifts of real-linear maps out of `ℂ`

`ContinuousLinearMap.exists_restrictScalars_eq_iff_map_I` characterizes when a real-linear map
out of `ℂ` has a complex-linear lift, using Mathlib’s `ContinuousLinearMap.complexOfReal`.
Applied to `fderiv ℝ f x` for a real-differentiable function in a complex coordinate, this
expresses the pointwise Cauchy–Riemann test for complex linearity of the differential.
-/

public section

namespace ContinuousLinearMap

open _root_.Complex (I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous real-linear map out of `ℂ` is the restriction of a continuous complex-linear
map exactly when it sends `I` to `I • ℓ 1`. -/
theorem exists_restrictScalars_eq_iff_map_I (ℓ : ℂ →L[ℝ] E) :
    (∃ L : ℂ →L[ℂ] E, L.restrictScalars ℝ = ℓ) ↔ ℓ I = I • ℓ 1 := by
  constructor
  · rintro ⟨L, rfl⟩
    have hI : L (I • (1 : ℂ)) = I • L 1 := L.map_smul I 1
    simpa only [smul_eq_mul, mul_one, ContinuousLinearMap.coe_restrictScalars'] using hI
  · intro h
    exact ⟨ℓ.complexOfReal h, ContinuousLinearMap.ext fun z ↦
      congrFun (ContinuousLinearMap.coe_complexOfReal h) z⟩

end ContinuousLinearMap
