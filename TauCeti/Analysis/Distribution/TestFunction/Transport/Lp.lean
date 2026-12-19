/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
public import TauCeti.Analysis.Distribution.TestFunction.Lp

/-!
# `Lᵖ` classes of transported test functions

Transport of test functions along a continuous linear equivalence `e : E ≃L[ℝ] E'`
(`ContinuousLinearEquiv.transportTestFunction`, `φ ↦ φ ∘ e.symm`) commutes, when `e.symm`
preserves the measures, with taking `Lᵖ` classes (`TestFunction.ambientToLp`), where it becomes
composition with `e.symm` on `Lᵖ` (`MeasureTheory.Lp.compMeasurePreserving`). For example
the reflection `ξ ↦ ξ(-·)` of test functions on the line is the transport along `-1`, which
preserves Lebesgue measure.

This result lives in its own file so that the transport file does not have to import the `Lᵖ`
theory of test functions.

## Main declarations

* `ContinuousLinearEquiv.ambientToLp_transportTestFunction`: the `Lᵖ` class of a transported test
  function is the `Lᵖ` class of the original composed with `e.symm`.
-/

public section

namespace ContinuousLinearEquiv

open Set TestFunction TopologicalSpace MeasureTheory
open scoped Distributions ENNReal

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [Algebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 F] {V : Opens E} {Ω : Opens E'} {n : ℕ∞}

/-- If `e.symm` carries the measure `μ'` on `E'` to the measure `μ` on `E`, the `Lᵖ(μ')` class of
a test function transported along `e` is the `Lᵖ(μ)` class of the original test function composed
with `e.symm`. -/
theorem ambientToLp_transportTestFunction [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
    [BorelSpace E'] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E} {μ' : Measure E'}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts μ'] (e : E ≃L[ℝ] E')
    (hVO : MapsTo e V Ω) (he : MeasurePreserving e.symm μ' μ) (φ : 𝓓^{n}(V, F)) :
    ambientToLp 𝕜 p μ' (transportTestFunction 𝕜 e hVO φ) =
      Lp.compMeasurePreserving e.symm he (ambientToLp 𝕜 p μ φ) := by
  have h : ⇑(transportTestFunction 𝕜 e hVO φ) = ⇑φ ∘ e.symm :=
    funext (transportTestFunction_apply e hVO φ)
  refine Lp.ext ((coeFn_ambientToLp _).trans ?_)
  rw [h]
  exact (he.quasiMeasurePreserving.ae_eq_comp (coeFn_ambientToLp φ)).symm.trans
    (Lp.coeFn_compMeasurePreserving _ he).symm

end ContinuousLinearEquiv
