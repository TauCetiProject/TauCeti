/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Conformal

/-!
# One-variable holomorphic differentials

In a complex coordinate, the Cauchy–Riemann identity can be tested on `1` and `Complex.I`.
`continuousLinearMap_complexOfReal_iff` expresses this as a scalar restriction criterion,
using Mathlib’s `ContinuousLinearMap.complexOfReal`. The formula
`continuousLinearMap_complexOfReal_apply` evaluates the resulting complex-linear map from
its value at `1`.
-/

public section

namespace TauCeti.Complex

open _root_.Complex (I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A continuous real-linear map out of `ℂ` is the restriction of a continuous complex-linear
map exactly when it sends `I` to `I • ℓ 1`. -/
theorem continuousLinearMap_complexOfReal_iff (ℓ : ℂ →L[ℝ] E) :
    (∃ L : ℂ →L[ℂ] E, L.restrictScalars ℝ = ℓ) ↔ ℓ I = I • ℓ 1 := by
  constructor
  · rintro ⟨L, rfl⟩
    have hI : L (I • (1 : ℂ)) = I • L 1 := L.map_smul I 1
    simpa only [smul_eq_mul, mul_one, ContinuousLinearMap.coe_restrictScalars'] using hI
  · intro h
    exact ⟨ℓ.complexOfReal h, ContinuousLinearMap.ext fun z ↦
      congrFun (ContinuousLinearMap.coe_complexOfReal h) z⟩

/-- The complex-linear map obtained from `ℓ` by the Cauchy–Riemann identity `h` acts by
scalar multiplication on `ℓ 1`. -/
@[simp]
theorem continuousLinearMap_complexOfReal_apply {ℓ : ℂ →L[ℝ] E} (h : ℓ I = I • ℓ 1) (z : ℂ) :
    ℓ.complexOfReal h z = z • ℓ 1 := by
  have hz : (ℓ.complexOfReal h) (z • (1 : ℂ)) = z • (ℓ.complexOfReal h) 1 :=
    (ℓ.complexOfReal h).map_smul z 1
  simpa only [smul_eq_mul, mul_one, ContinuousLinearMap.coe_complexOfReal] using hz

end TauCeti.Complex
