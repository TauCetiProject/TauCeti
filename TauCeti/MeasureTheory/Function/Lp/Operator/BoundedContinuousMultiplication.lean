/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Bounded continuous operator-valued functions acting on `Lᵖ`

A bounded continuous operator-valued function `F : α →ᵇ (E →L[𝕜] E')` acts on `Lᵖ(μ, E)` by
`f ↦ (x ↦ F x (f x))`, for every measure `μ`. This is the action
`MeasureTheory.Lp.operatorMultiplication` of the class of `F` in `L∞`
(`BoundedContinuousFunction.toLpTop`). This file bundles the composite as a continuous bilinear map,
the operator-valued counterpart of `BoundedContinuousFunction.mulLpL`. It is the case of the
application of operators to vectors in `ContinuousLinearMap.boundedContinuousHolderL`.

## Main definitions

* `BoundedContinuousFunction.operatorMulLpL μ p`: pointwise application `(F, f) ↦ (x ↦ F x (f x))`
  of bounded continuous operator-valued functions to `Lᵖ(μ, E)`, as a continuous bilinear map.

## Main results

* `BoundedContinuousFunction.coeFn_operatorMulLpL`: `operatorMulLpL μ p F f` is almost everywhere
  `x ↦ F x (f x)`.
* `BoundedContinuousFunction.operatorMulLpL_eq_boundedContinuousHolderL`: `operatorMulLpL` is the
  action of bounded continuous functions through the application of operators to vectors.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {α 𝕜 E E' : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [SecondCountableTopologyEither α (E →L[𝕜] E')] (μ : Measure α) (p : ℝ≥0∞)
  [Fact (1 ≤ p)]

/-- Pointwise application of bounded continuous operator-valued functions to `Lᵖ(μ, E)`, as a
continuous bilinear map: the action `MeasureTheory.Lp.operatorMultiplication` of the class of the
multiplier in `L∞`. It is linear and continuous in the multiplier and allows `p = ∞`. For a single
multiplier that need not be strongly measurable, and `p < ∞`, see
`BoundedContinuousFunction.mulLp`. -/
def operatorMulLpL : (α →ᵇ (E →L[𝕜] E')) →L[𝕜] Lp E p μ →L[𝕜] Lp E' p μ :=
  (Lp.operatorMultiplication p).comp (toLpTop μ 𝕜)

/-- `operatorMulLpL μ p F` is the action of the class of `F` in `L∞`. -/
theorem operatorMulLpL_apply (F : α →ᵇ (E →L[𝕜] E')) :
    operatorMulLpL μ p F = Lp.operatorMultiplication p (toLpTop μ 𝕜 F) := (rfl)

/-- `operatorMulLpL μ p F f` is almost everywhere the pointwise application `x ↦ F x (f x)`. -/
theorem coeFn_operatorMulLpL (F : α →ᵇ (E →L[𝕜] E')) (f : Lp E p μ) :
    operatorMulLpL μ p F f =ᵐ[μ] fun x ↦ F x (f x) := by
  rw [operatorMulLpL_apply]
  filter_upwards [Lp.operatorMultiplication_ae (toLpTop μ 𝕜 F) f, coeFn_toLpTop μ (𝕜 := 𝕜) F]
    with x h₁ h₂
  rw [h₁, h₂]

/-- `operatorMulLpL` is the action of bounded continuous functions on `Lᵖ` through the bilinear map
`(T, v) ↦ T v`. -/
theorem operatorMulLpL_eq_boundedContinuousHolderL :
    operatorMulLpL (𝕜 := 𝕜) (E := E) (E' := E') μ p =
      (ContinuousLinearMap.id 𝕜 (E →L[𝕜] E')).boundedContinuousHolderL μ p :=
  ContinuousLinearMap.ext fun F ↦ ContinuousLinearMap.ext fun f ↦ Lp.ext <|
    (coeFn_operatorMulLpL μ p F f).trans
      ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] E')).coeFn_boundedContinuousHolderL μ p F f).symm

end BoundedContinuousFunction
