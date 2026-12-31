/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Analysis.LocallyConvex.CompactConvergence
import TauCeti.Analysis.LocallyConvex.Reflexive
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Montel
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual

/-!
# Bundle tests are dense in the distributional sections

Let `V` be a smooth real vector bundle of finite rank over a boundaryless Hausdorff `σ`-compact
manifold `M`. This file shows that the distributional sections of the compactly supported smooth
sections of `V` are dense in the space of all distributional sections of `V`, for its topology of
compact convergence (`TauCeti.BundleDistribution.denseRange_ofSection`). So a continuous map on
distributional sections is determined by its values on compactly supported smooth sections.

By the Hahn–Banach theorem it suffices that a continuous functional on the distributional sections
which vanishes on the tests is zero. The dual-density tests form a Montel space
(`TauCeti.BundleTest.instMontelSpace`), so such a functional is evaluation at a dual-density test
(`MontelSpace.surjective_applyₗ`), and a dual-density test pairing to zero with all tests is zero
(`TauCeti.BundleTest.ofSectionApplyCLM_injective`).

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 28 (density of the test functions in the spaces of distributions).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §4.1 (approximation of distributions by test functions).
-/

public section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **Bundle tests are dense in the distributional sections**, for the topology of compact
convergence: the distributional sections of the compactly supported smooth sections of `V` are
dense. -/
theorem denseRange_ofSection :
    DenseRange fun u : BundleTest I F V ↦ (ofSection I F (⇑u) : BundleDistribution I M F V) := by
  let S : Submodule ℝ (BundleDistribution I M F V) :=
    LinearMap.range (ofContMDiffSection I F V ∘ₗ BundleTest.toSection ℝ I F V)
  have hval (u : BundleTest I F V) :
      (ofContMDiffSection I F V ∘ₗ BundleTest.toSection ℝ I F V) u = ofSection I F (⇑u) := by
    rw [LinearMap.comp_apply, ofContMDiffSection_apply]
    exact congrArg (ofSection I F) (funext (BundleTest.toSection_apply u))
  have hS : Set.range (fun u : BundleTest I F V ↦ (ofSection I F (⇑u) : BundleDistribution I M F V))
      = S := congrArg Set.range (funext hval).symm
  rw [DenseRange, hS]
  by_contra hd
  obtain ⟨T, hT⟩ := (Set.ne_univ_iff_exists_notMem _).1 (mt dense_iff_closure_eq.2 hd)
  -- A continuous functional which is bounded below on `S` vanishes on `S`.
  obtain ⟨f, c, hfT, hfS⟩ :=
    geometric_hahn_banach_point_closed S.convex.closure isClosed_closure hT
  have hf0 (y : BundleDistribution I M F V) (hy : y ∈ S) : f y = 0 := by
    by_contra h
    have := hfS _ (subset_closure (S.smul_mem (c / f y) hy))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at this
    exact lt_irrefl _ this
  -- It is evaluation at a dual-density test `k`, which pairs to zero with all tests.
  obtain ⟨k, hk⟩ := MontelSpace.surjective_applyₗ (𝕜 := ℝ) (E := DualDensityTest I M F V)
    (f ∘L (ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id ℝ)
      (DualDensityTest I M F V) ℝ).toContinuousLinearMap)
  have hfk (R : BundleDistribution I M F V) : f R = R k := by
    have h := DFunLike.congr_fun hk ((ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id ℝ)
      (DualDensityTest I M F V) ℝ).symm R)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← h, ContinuousLinearMap.applyₗ_apply_apply,
      ContinuousLinearEquiv.toCompactConvergenceCLM_symm_apply]
  have hk0 : k = 0 := BundleTest.ofSectionApplyCLM_injective <| ContinuousLinearMap.ext fun u ↦ by
    rw [BundleTest.ofSectionApplyCLM_apply, BundleTest.ofSectionApplyCLM_apply, map_zero, ← hfk]
    exact hf0 _ ⟨u, hval u⟩
  have h0 := hfS 0 (subset_closure S.zero_mem)
  rw [hfk, hk0, map_zero] at hfT
  rw [map_zero] at h0
  exact lt_asymm hfT h0

end TauCeti.BundleDistribution
