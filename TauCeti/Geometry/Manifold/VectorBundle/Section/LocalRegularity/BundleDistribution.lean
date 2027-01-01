/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleMap

/-!
# Local regularity of distributional sections under bundle maps and complexification

A smooth bundle map `A : V → W` between smooth real vector bundles over `M` acts on distributional
sections (`TauCeti.BundleDistribution.mapCLM`) as the transpose of precomposition of dual-density
tests with `A`. So it preserves every invariant notion of local regularity
(`Distribution.IsInvariantLocalRegularity`), for instance being `H^{s,p}` near a point for
`1 < p < ∞`.

This applies to the real part `u ↦ Re u` (`TauCeti.BundleDistribution.realPartCLM`) and the
inclusion `v ↦ 1 ⊗ v` (`TauCeti.BundleDistribution.oneTmulCLM`), which relate the distributional
sections of `V` and of its complexification `ℂ ⊗ V`. Since `Re (1 ⊗ v) = v`, the distributional
section `1 ⊗ v` is exactly as regular as `v` near every point. This is how local regularity theorems
for complex bundles are applied to real ones; the corresponding statements for wave front sets are
in `TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Complexification`.

## Main results

* `TauCeti.BundleTest.IsLocallyAt.mapCLM`: smooth bundle maps acting on distributional sections
  preserve invariant notions of local regularity.
* `TauCeti.BundleDistribution.isLocallyAt_oneTmulCLM_iff`,
  `TauCeti.BundleDistribution.isLocallyMemSobolevAt_oneTmulCLM_iff`: `1 ⊗ v` is as regular as `v`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles, and their multiplication by
  smooth bundle maps).
-/

public section

noncomputable section

open Bundle Distribution TopologicalSpace TauCeti.BundleTest
open scoped ContDiff Manifold TensorProduct ENNReal Distributions

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  {Q : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → Prop} {x : M}

/-- **Smooth bundle maps preserve local regularity of distributional sections.** For an invariant
notion of local regularity `Q`, if a distributional section `T` of `V` satisfies `Q` near a point,
so does its image under a smooth section `A` of the hom bundle `Hom(V, W)`. -/
theorem BundleTest.IsLocallyAt.mapCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
    {A : ∀ x, V x →L[ℝ] W x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))
    (hQ : IsInvariantLocalRegularity Q) {T : BundleDistribution I M F V 𝕜}
    (h : IsLocallyAt Q T x) : IsLocallyAt Q (BundleDistribution.mapCLM hA T) x := by
  rw [BundleDistribution.mapCLM_eq_localOperatorDualCLM]
  exact h.localOperatorDualCLM_mapLinearMap _ hQ

namespace BundleDistribution

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]

/-- For an invariant notion of local regularity `Q`, if a distributional section of `ℂ ⊗ V`
satisfies `Q` near a point, so does its real part. -/
theorem isLocallyAt_realPartCLM (hQ : IsInvariantLocalRegularity Q)
    {u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜}
    (h : IsLocallyAt Q u x) : IsLocallyAt Q (realPartCLM u) x := by
  rw [realPartCLM_eq_mapCLM]
  exact h.mapCLM _ hQ

/-- For an invariant notion of local regularity `Q`, the distributional section `1 ⊗ v` of `ℂ ⊗ V`
satisfies `Q` near a point exactly when `v` does. -/
theorem isLocallyAt_oneTmulCLM_iff (hQ : IsInvariantLocalRegularity Q)
    {v : BundleDistribution I M F V 𝕜} :
    IsLocallyAt Q (oneTmulCLM v) x ↔ IsLocallyAt Q v x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using isLocallyAt_realPartCLM hQ h
  · rw [oneTmulCLM_eq_mapCLM]
    exact h.mapCLM _ hQ

/-- Let `1 < p < ∞`. The distributional section `1 ⊗ v` of `ℂ ⊗ V` is `H^{s,p}` near a point exactly
when `v` is. -/
theorem isLocallyMemSobolevAt_oneTmulCLM_iff [MeasurableSpace E] [BorelSpace E] {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {v : BundleDistribution I M F V 𝕜} :
    IsLocallyMemSobolevAt s p (oneTmulCLM v) x ↔ IsLocallyMemSobolevAt s p v x := by
  simp only [isLocallyMemSobolevAt_def]
  exact isLocallyAt_oneTmulCLM_iff (isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)

end BundleDistribution

end TauCeti
