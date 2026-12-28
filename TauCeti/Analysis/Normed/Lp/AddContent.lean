/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Measure.AddContent
public import TauCeti.Analysis.Normed.Lp.Indicator
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# The finitely additive measure of a linear map out of `ℓ^∞`

A linear map `φ` out of `ℓ^∞` gives a finitely additive set function `s ↦ φ 1_s` on all subsets,
`LinearMap.toAddContentLpInfty φ`, where `1_s` is the indicator function `lp.indicatorOne 𝕜 s`. It
is bounded by `‖φ‖` when `φ` is continuous.

## Main definitions

* `LinearMap.toAddContentLpInfty`: the finitely additive set function `s ↦ φ 1_s`.
-/

public section

open Set MeasureTheory
open scoped ENNReal

variable {ι 𝕜 : Type*} [NormedField 𝕜]

/-- The finitely additive set function `s ↦ φ 1_s` of a linear map `φ` out of `ℓ^∞`. -/
noncomputable def LinearMap.toAddContentLpInfty {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E) : AddContent E (univ : Set (Set ι)) :=
  isSetRing_univ.addContent_of_union (fun s => φ (lp.indicatorOne 𝕜 s)) (by simp)
    fun _ _ h => by rw [lp.indicatorOne_union 𝕜 h, map_add]

@[simp 900] -- Prefer normalization at the whole space to expanding the content.
theorem LinearMap.toAddContentLpInfty_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E) (s : Set ι) :
    φ.toAddContentLpInfty s = φ (lp.indicatorOne 𝕜 s) := (rfl)

/-- The total mass of `s ↦ φ 1_s` is the value of `φ` at the constant function `1`. -/
@[simp]
theorem LinearMap.toAddContentLpInfty_univ {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E) : φ.toAddContentLpInfty univ = φ 1 := by
  simp

/-- The set function `s ↦ φ 1_s` of a continuous linear map `φ` out of `ℓ^∞` is bounded by `‖φ‖`. -/
theorem ContinuousLinearMap.norm_toAddContentLpInfty_le {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →L[𝕜] E) (s : Set ι) :
    ‖(φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E).toAddContentLpInfty s‖ ≤ ‖φ‖ :=
  (φ.le_opNorm_of_le (lp.norm_indicatorOne_le 𝕜 s)).trans_eq (mul_one _)
