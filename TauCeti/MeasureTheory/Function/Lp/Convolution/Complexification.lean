/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Convolution commutes with the complexification of real `Lᵖ` fields

Let `X` be a real inner product space and `μ` a measure. The complexification `f ↦ f + 0 i` of
real fields, postcomposition with `WithLp.complexificationOfRealₗᵢ X`, is the linear isometry
`(WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ p μ` from `Lᵖ(μ; X)` to `Lᵖ(μ; X_ℂ)`. It lets real
fields be measured by norms defined for complex ones, such as Mathlib's Bessel-potential norms or
Plancherel's theorem.

## Main declarations

* `TauCeti.compLpₗᵢ_complexificationOfRealₗᵢ_convolutionLp`: the complexification commutes with
  convolution with a real kernel.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The complexification of real `Lᵖ` fields commutes with convolution with a real kernel. -/
theorem compLpₗᵢ_complexificationOfRealₗᵢ_convolutionLp {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace X] (hp : p ≠ ∞) (k : E → ℝ)
    (f : Lp X p μ) :
    (WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ p μ (convolutionLp hp k μ f) =
      convolutionLp hp k μ ((WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ p μ f) := by
  rw [← LinearIsometry.toContinuousLinearMap_compLp,
    ← LinearIsometry.toContinuousLinearMap_compLp]
  exact compLpL_convolutionLp hp k _ f

end TauCeti
