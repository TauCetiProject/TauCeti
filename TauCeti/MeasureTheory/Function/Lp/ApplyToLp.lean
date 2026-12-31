/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# A field of operators as an operator to `Lᵖ`

Let `f : α → E →L[𝕜] F` be a field of continuous linear maps on a measure space. When `f` is in
`Lᵖ(μ)`, every `x ∈ E` gives a field `a ↦ f a x` in `Lᵖ(μ; F)`, and `x ↦ [a ↦ f a x]` is a
continuous linear map `TauCeti.applyToLpL f p μ : E →L[𝕜] Lp F p μ`, with the junk value `0` when
`f` is not in `Lᵖ(μ)`. It is the evaluation `ContinuousLinearMap.apply`, applied pointwise by
`ContinuousLinearMap.compLpL₂`, at the class of `f`.

## Main definitions and results

* `TauCeti.applyToLpL`: the operator `x ↦ [a ↦ f a x]`.
* `TauCeti.coeFn_applyToLpL`: it acts pointwise when `f` is in `Lᵖ(μ)`.
* `TauCeti.applyToLpL_of_not_memLp`: it is `0` when `f` is not in `Lᵖ(μ)`.
* `TauCeti.applyToLpL_zero`: it is `0` for the zero field.
* `TauCeti.applyToLpL_congr_ae`: it depends only on the class of `f` modulo null sets.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α 𝕜 E F : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : α → E →L[𝕜] F} {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

/-- **A field of operators as an operator to `Lᵖ`.** For a field `f : α → E →L[𝕜] F` in `Lᵖ(μ)` it
sends `x ∈ E` to the class in `Lᵖ(μ; F)` of `a ↦ f a x`. It is `0` by convention when `f` is not in
`Lᵖ(μ)`. -/
def applyToLpL (f : α → E →L[𝕜] F) (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    E →L[𝕜] Lp F p μ :=
  open scoped Classical in
  if h : MemLp f p μ then ((ContinuousLinearMap.apply 𝕜 F).compLpL₂ p μ).flip (h.toLp _) else 0

/-- The operator is `0` by convention when the field is not in `Lᵖ`. -/
theorem applyToLpL_of_not_memLp (h : ¬ MemLp f p μ) : applyToLpL f p μ = 0 :=
  dite_eq_right h

/-- When the field is in `Lᵖ`, the operator it defines acts pointwise. -/
theorem coeFn_applyToLpL (h : MemLp f p μ) (x : E) :
    applyToLpL f p μ x =ᵐ[μ] fun a ↦ f a x := by
  rw [applyToLpL, dite_eq_left h, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply]
  filter_upwards [ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.apply 𝕜 F x) (h.toLp _),
    h.coeFn_toLp] with a h₁ h₂
  rw [h₁, h₂, ContinuousLinearMap.apply_apply]

/-- The operator of the zero field is `0`. -/
@[simp]
theorem applyToLpL_zero : applyToLpL (0 : α → E →L[𝕜] F) p μ = 0 := by
  rw [applyToLpL, dite_eq_left (MemLp.zero (ε := E →L[𝕜] F)), MemLp.toLp_zero, map_zero]

/-- Fields that agree almost everywhere define the same operator. -/
theorem applyToLpL_congr_ae {g : α → E →L[𝕜] F} (h : f =ᵐ[μ] g) :
    applyToLpL f p μ = applyToLpL g p μ := by
  by_cases hf : MemLp f p μ
  · rw [applyToLpL, applyToLpL, dite_eq_left hf, dite_eq_left (hf.ae_eq h),
      MemLp.toLp_congr hf (hf.ae_eq h) h]
  · rw [applyToLpL_of_not_memLp hf, applyToLpL_of_not_memLp fun hg ↦ hf (hg.ae_eq h.symm)]

end TauCeti
