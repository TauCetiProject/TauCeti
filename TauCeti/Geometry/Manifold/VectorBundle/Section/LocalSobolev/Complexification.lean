/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleDistribution

/-!
# Local `H^{s,p}` regularity and complexification of distributional sections

Let `V` be a smooth real vector bundle and let `1 < p < ∞`. A distributional section `v` of `V` is
`H^{s,p}` near a point exactly when the distributional section `1 ⊗ v` of the complexification
`ℂ ⊗ V` (`TauCeti.BundleDistribution.oneTmulCLM`) is
(`TauCeti.BundleDistribution.isLocallyMemSobolevAt_oneTmulCLM_iff`). So local `H^{s,p}` regularity
theorems for complex bundles apply to real ones.

This is the `H^{s,p}` case of `TauCeti.BundleDistribution.isLocallyAt_oneTmulCLM_iff`, which holds
for every invariant notion of local regularity.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles, and their multiplication by
  smooth bundle maps).
-/

public section

noncomputable section

open Bundle Distribution TauCeti.BundleTest
open scoped ContDiff Manifold TensorProduct ENNReal

namespace TauCeti.BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- Let `1 < p < ∞`. The distributional section `1 ⊗ v` of `ℂ ⊗ V` is `H^{s,p}` near a point exactly
when `v` is. -/
theorem isLocallyMemSobolevAt_oneTmulCLM_iff {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {v : BundleDistribution I M F V 𝕜} {x : M} :
    IsLocallyMemSobolevAt s p (oneTmulCLM v) x ↔ IsLocallyMemSobolevAt s p v x := by
  simp only [isLocallyMemSobolevAt_def]
  exact isLocallyAt_oneTmulCLM_iff (isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)

end TauCeti.BundleDistribution
