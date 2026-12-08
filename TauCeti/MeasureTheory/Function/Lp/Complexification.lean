/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Convolution
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The complexification of real `Lᵖ` fields

Let `X` be a real inner product space and `μ` a measure. The complexification `f ↦ f + 0 i` of
real fields, postcomposition with `WithLp.complexificationOfRealₗᵢ X`, is a linear isometry from
`Lᵖ(μ; X)` to `Lᵖ(μ; X_ℂ)` (`TauCeti.complexificationLp`). It lets real fields be measured by
norms defined for complex ones, such as Mathlib's Bessel-potential norms or Plancherel's theorem.
As a continuous linear map it is the postcomposition `ContinuousLinearMap.compLpL`, by
`LinearIsometry.toContinuousLinearMap_compLpₗᵢ`.

## Main declarations

* `TauCeti.complexificationLp`: the complexification of real `Lᵖ` fields.
* `TauCeti.complexificationLp_convolutionLp`: it commutes with convolution with a real kernel.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

variable (X) in
/-- The complexification of real `Lᵖ` fields, `f ↦ f + 0 i`. -/
abbrev complexificationLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) :
    Lp X p μ →ₗᵢ[ℝ] Lp (WithLp 2 (Complexification X)) p μ :=
  (WithLp.complexificationOfRealₗᵢ X).compLpₗᵢ p μ

/-- The complexification of real `Lᵖ` fields commutes with convolution with a real kernel. -/
theorem complexificationLp_convolutionLp {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace X] (hp : p ≠ ∞) (k : E → ℝ)
    (f : Lp X p μ) :
    complexificationLp X p μ (convolutionLp hp k μ f) =
      convolutionLp hp k μ (complexificationLp X p μ f) := by
  have h := congr($(LinearIsometry.toContinuousLinearMap_compLpₗᵢ p μ
    (WithLp.complexificationOfRealₗᵢ X)) (convolutionLp hp k μ f))
  have h' := congr($(LinearIsometry.toContinuousLinearMap_compLpₗᵢ p μ
    (WithLp.complexificationOfRealₗᵢ X)) f)
  simp only [LinearIsometry.coe_toContinuousLinearMap] at h h'
  rw [h, h']
  exact compLpL_convolutionLp hp k _ f

end TauCeti
