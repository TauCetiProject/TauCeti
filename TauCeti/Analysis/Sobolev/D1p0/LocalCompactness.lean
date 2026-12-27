/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Restriction
public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Distribution.TestFunction.Basic

/-!
# Local Rellich compactness for homogeneous Sobolev spaces

For finite Sobolev exponent `q`, restriction from `D^{1,p}_0(Ω)` to `Lᵖ(V)` is compact for
every bounded open subset `V ⊆ Ω`. This includes the embedding on a bounded domain itself,
without any boundary regularity assumption. Extension by zero lets us apply local Rellich
compactness on a ball containing the closure of `V`.
-/

public section

noncomputable section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace TauCeti.D1p0

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω V : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Restriction of homogeneous Sobolev functions with zero boundary values to any bounded
open subset is compact into `Lᵖ`. -/
theorem isCompactOperator_value_restrictW1pL (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hVΩ : V ≤ Ω) (hV : Bornology.IsBounded (V : Set E)) :
    letI : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_restrict.mpr hV.measure_lt_top.ne
    IsCompactOperator ((W1p.value (mu := μ)).comp (restrictW1pL hq hexp hVΩ)) := by
  let _ : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_restrict.mpr hV.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hV.closure.subset_ball (0 : E)
  let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  have hVU : closure (V : Set E) ⊆ (U : Set E) := hR
  have h : V ≤ U := SetLike.coe_subset_coe.mp (subset_closure.trans hVU)
  let _ : IsFiniteMeasure (μ.restrict U) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  -- On test functions both routes give the same value on V.
  have heq : (W1p.value (mu := μ)).comp (restrictW1pL hq hexp hVΩ) =
      (W1p.value.comp (W1p.restrictL h)).comp
        ((restrictW1pL hq hexp le_top).comp (extendByZeroₗᵢ le_top).toContinuousLinearMap) := by
    apply DFunLike.coe_injective
    refine denseRange_ofTestFunctionₗ.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun φ ↦ Lp.ext ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, W1p.restrictL_restrictL,
      LinearIsometry.coe_toContinuousLinearMap, extendByZeroₗᵢ_ofTestFunctionₗ,
      restrictW1pL_ofTestFunctionₗ]
    refine (W1p.value_restrictL_ofTestFunctionₗ_ae hVΩ φ).trans
      (.trans ?_ (W1p.value_restrictL_ofTestFunctionₗ_ae (h.trans le_top)
        (TestFunction.monoCLM ℝ φ)).symm)
    rw [TestFunction.coe_monoCLM_of_le le_rfl le_top]
  rw [heq]
  exact (W1p.isCompactOperator_value_restrictL hV.isCompact_closure hVU).comp_clm _

end TauCeti.D1p0
