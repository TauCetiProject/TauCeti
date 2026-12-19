/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic

/-!
# Chart quantizations of classical symbols on the Sobolev spaces of a manifold

Let `M` be a manifold modelled on `ℝⁿ`, read through finitely many charts `eᵢ` of its maximal
atlas and cutoffs `φᵢ` whose readings on `M` add up to `1`. For classical symbols `cᵢ` with compact
spatial support and cutoffs `θᵢ`, `ψᵢ` in the charts `eᵢ`, the chart quantization on the Sobolev
scale (`TauCeti.chartSobolevQuantization`) agrees on smooth functions with the sum of the chart
quantizations `θᵢ Op(cᵢ) ψᵢ` (`OpenPartialHomeomorph.chartQuantization`), each a classical
pseudodifferential operator on smooth functions.

## Main results

* `TauCeti.chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization`: on smooth
  functions, the chart quantization of classical symbols on the Sobolev scale is the sum of their
  chart quantizations.
-/

public section

noncomputable section

open OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- On smooth functions, the chart quantization `∑ᵢ θᵢ Op(cᵢ) ψᵢ` of classical symbols `cᵢ` on the
Sobolev scale is the sum of the chart quantizations of the `cᵢ`. -/
theorem chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {m : ℝ}
    {θ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} (c : ι → ClassicalSymbol n ℂ ℂ m)
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport) (r : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevQuantization he φ θ ψ (fun i ↦ (c i).toSymbol) hc r (toChartSobolevSpace he φ r u) =
      toChartSobolevSpace he φ (r - m)
        ((∑ i, (e i).chartQuantization (he i) (θ i) (ψ i) (c i)) u) := by
  rw [chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ]
  simp only [patchedSymbolQuantization_apply, LinearMap.sum_apply,
    chartQuantization_eq_complexCutoffPullback]

end TauCeti
