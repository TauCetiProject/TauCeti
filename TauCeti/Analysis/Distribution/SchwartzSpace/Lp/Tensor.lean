/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Identifying Bochner operators on Schwartz tensors

A continuous linear map out of Bochner `Lᵖ`, for finite `p`, is determined by its values
on scalar Schwartz functions tensored with individual vectors. This combines scalar
Schwartz density with density of elementary tensors in Bochner `Lᵖ`. The fibre may be
infinite dimensional, and the measure may be any measure of temperate growth.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Continuous linear maps on Bochner `Lᵖ`, for finite `p`, are determined by scalar Schwartz
functions tensored with individual vectors. The fibre need not be finite dimensional. -/
theorem ext_schwartzMap_smul_toLp
    {𝕂 : Type*} [RCLike 𝕂] [NormedSpace 𝕂 F]
    (hp_top : p ≠ ∞) {M : Type*} [TopologicalSpace M] [T2Space M]
    [AddCommMonoid M] [Module 𝕂 M] {A B : Lp F p μ →L[𝕂] M}
    (h : ∀ (φ : 𝓢(E, 𝕂)) (x : F),
      A ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton 𝕂 x)).toLp p μ) =
        B ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton 𝕂 x)).toLp p μ)) :
    A = B := by
  have ht (φ : Lp 𝕂 p μ) (x : F) :
      A ((ContinuousLinearMap.toSpanSingleton 𝕂 x).compLp φ) =
        B ((ContinuousLinearMap.toSpanSingleton 𝕂 x).compLp φ) := by
    have he := ContinuousLinearMap.ext_schwartzMap_toLp (𝕜 := 𝕂) hp_top
      (A := A.comp ((ContinuousLinearMap.toSpanSingleton 𝕂 x).compLpL p μ))
      (B := B.comp ((ContinuousLinearMap.toSpanSingleton 𝕂 x).compLpL p μ))
      (fun ψ ↦ by simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compLpL_apply, ← SchwartzMap.toLp_postcompCLM] using h ψ x)
    exact congrArg (fun L ↦ L φ) he
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top (𝕜 := 𝕂) (E := F) (μ := μ) hp_top)
  apply ContinuousLinearMap.ext
  exact fun f ↦ hd.induction
    (LinearMap.eqOn_span' (f := A.toLinearMap) (g := B.toLinearMap)
      (by rintro g ⟨φ, x, rfl⟩; exact ht φ x))
    (isClosed_eq A.continuous B.continuous) f

end ContinuousLinearMap
