/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LittleBesov
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleMap

/-!
# Smooth bundle maps preserve local Besov regularity

A smooth bundle map `A : V → W` between smooth real vector bundles acts on distributional sections
(`TauCeti.BundleDistribution.mapCLM`) and preserves local Besov regularity `B^s_{p,q}` and local
little Besov regularity `b^s_{p,∞}`, for every real `s` and `1 ≤ p, q ≤ ∞`. For `p = q = ∞` these
are statements about the local Hölder–Zygmund spaces.

## Main results

* `TauCeti.BundleTest.IsLocallyMemBesovAt.mapCLM`,
  `TauCeti.BundleTest.IsLocallyMemLittleBesovAt.mapCLM`: smooth bundle maps preserve local Besov
  regularity of distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles, and their multiplication by
  smooth bundle maps).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §2.8 (pointwise multipliers of Besov
  spaces).
-/

public section

noncomputable section

open Bundle Distribution
open scoped ContDiff Manifold ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {x : M}

namespace BundleTest

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I] {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))
  {T : BundleDistribution I M F V}

/-- **Smooth bundle maps preserve local Besov regularity of distributional sections.** If a
distributional section `T` of `V` is `B^s_{p,q}` near a point, so is its image under a smooth
section `A` of the hom bundle `Hom(V, W)`. -/
theorem IsLocallyMemBesovAt.mapCLM [Fact (1 ≤ q)] (h : IsLocallyMemBesovAt φ s p q T x) :
    IsLocallyMemBesovAt φ s p q (BundleDistribution.mapCLM hA T) x := by
  rw [isLocallyMemBesovAt_def] at h ⊢
  rw [BundleDistribution.mapCLM_eq_localOperatorDualCLM]
  exact h.localOperatorDualCLM_mapLinearMap _
    (isInvariantLocalRegularity_isLocallyMemBesovAt φ p q s)

/-- **Smooth bundle maps preserve local little Besov regularity of distributional sections.** If a
distributional section `T` of `V` is `b^s_{p,∞}` near a point, so is its image under a smooth
section `A` of the hom bundle `Hom(V, W)`. -/
theorem IsLocallyMemLittleBesovAt.mapCLM (h : IsLocallyMemLittleBesovAt φ s p T x) :
    IsLocallyMemLittleBesovAt φ s p (BundleDistribution.mapCLM hA T) x := by
  rw [isLocallyMemLittleBesovAt_def] at h ⊢
  rw [BundleDistribution.mapCLM_eq_localOperatorDualCLM]
  exact h.localOperatorDualCLM_mapLinearMap _
    (isInvariantLocalRegularity_isLocallyMemLittleBesovAt φ p s)

end BundleTest

end TauCeti
