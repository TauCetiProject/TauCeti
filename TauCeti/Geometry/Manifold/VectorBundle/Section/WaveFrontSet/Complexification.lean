/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap

/-!
# Wave front sets and conjugation of distributional sections

Let `V → M` be a smooth real vector bundle. Conjugation `u ↦ ū`, the real and imaginary parts
`u ↦ Re u` and `u ↦ Im u`, and the inclusion `v ↦ 1 ⊗ v` relate the distributional sections of `V`
and of its complexification `ℂ ⊗ V` (`TauCeti.BundleDistribution.conjCLM`,
`TauCeti.BundleDistribution.realPartCLM`, `TauCeti.BundleDistribution.imaginaryPartCLM`,
`TauCeti.BundleDistribution.oneTmulCLM`). They are actions of smooth bundle maps, so none of them
enlarges the wave front set, the `H^s` wave front set or the singular support. So conjugation
preserves these sets, and so does `v ↦ 1 ⊗ v`, whose left inverse is the real part. This is how
regularity statements for complex bundles are applied to real ones.

## Main results

* `TauCeti.BundleDistribution.waveFrontSet_conjCLM`,
  `TauCeti.BundleDistribution.sobolevWaveFrontSet_conjCLM`,
  `TauCeti.BundleDistribution.singularSupport_conjCLM`: `ū` is as regular as `u`.
* `TauCeti.BundleDistribution.waveFrontSet_oneTmulCLM`,
  `TauCeti.BundleDistribution.sobolevWaveFrontSet_oneTmulCLM`,
  `TauCeti.BundleDistribution.singularSupport_oneTmulCLM`: `1 ⊗ v` is as regular as `v`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §8.2 (wave front sets of distributional sections of vector bundles).
-/

public section

noncomputable section

open Bundle TauCeti.BundleTest
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-- **Conjugation of the fibres preserves the wave front set** of a distributional section. -/
@[simp]
theorem waveFrontSet_conjCLM
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    waveFrontSet I (conjCLM u) = waveFrontSet I u := by
  rw [conjCLM_eq_mapCLM]
  exact waveFrontSet_mapCLM _ contMDiff_tmulConjCLM_bundle (fun _ _ ↦ by simp) u

/-- The distributional section `1 ⊗ v` has the wave front set of `v`. -/
@[simp]
theorem waveFrontSet_oneTmulCLM (v : BundleDistribution I M F V 𝕜) :
    waveFrontSet I (oneTmulCLM v) = waveFrontSet I v := by
  rw [oneTmulCLM_eq_mapCLM]
  exact waveFrontSet_mapCLM _ contMDiff_realPartCLM_bundle (fun _ _ ↦ by simp) v

/-- Taking the real part does not enlarge the wave front set of a distributional section. -/
theorem waveFrontSet_realPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    waveFrontSet I (realPartCLM u) ⊆ waveFrontSet I u := by
  rw [realPartCLM_eq_mapCLM]
  exact waveFrontSet_mapCLM_subset _ u

/-- Taking the imaginary part does not enlarge the wave front set of a distributional section. -/
theorem waveFrontSet_imaginaryPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    waveFrontSet I (imaginaryPartCLM u) ⊆ waveFrontSet I u := by
  rw [imaginaryPartCLM_eq_mapCLM]
  exact waveFrontSet_mapCLM_subset _ u

variable [MeasurableSpace E] [BorelSpace E]

/-- Conjugation of the fibres preserves the `H^s` wave front set of a distributional section. -/
@[simp]
theorem sobolevWaveFrontSet_conjCLM (s : ℝ)
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    sobolevWaveFrontSet I s (conjCLM u) = sobolevWaveFrontSet I s u := by
  rw [conjCLM_eq_mapCLM]
  exact sobolevWaveFrontSet_mapCLM _ contMDiff_tmulConjCLM_bundle (fun _ _ ↦ by simp) s u

/-- The distributional section `1 ⊗ v` has the `H^s` wave front set of `v`. -/
@[simp]
theorem sobolevWaveFrontSet_oneTmulCLM (s : ℝ) (v : BundleDistribution I M F V 𝕜) :
    sobolevWaveFrontSet I s (oneTmulCLM v) = sobolevWaveFrontSet I s v := by
  rw [oneTmulCLM_eq_mapCLM]
  exact sobolevWaveFrontSet_mapCLM _ contMDiff_realPartCLM_bundle (fun _ _ ↦ by simp) s v

/-- Taking the real part does not enlarge the `H^s` wave front set of a distributional section. -/
theorem sobolevWaveFrontSet_realPartCLM_subset (s : ℝ)
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    sobolevWaveFrontSet I s (realPartCLM u) ⊆ sobolevWaveFrontSet I s u := by
  rw [realPartCLM_eq_mapCLM]
  exact sobolevWaveFrontSet_mapCLM_subset _ s u

/-- Taking the imaginary part does not enlarge the `H^s` wave front set of a distributional
section. -/
theorem sobolevWaveFrontSet_imaginaryPartCLM_subset (s : ℝ)
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    sobolevWaveFrontSet I s (imaginaryPartCLM u) ⊆ sobolevWaveFrontSet I s u := by
  rw [imaginaryPartCLM_eq_mapCLM]
  exact sobolevWaveFrontSet_mapCLM_subset _ s u

/-- Conjugation of the fibres preserves the singular support of a distributional section. -/
@[simp]
theorem singularSupport_conjCLM
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    singularSupport I (conjCLM u) = singularSupport I u := by
  rw [conjCLM_eq_mapCLM]
  exact singularSupport_mapCLM _ contMDiff_tmulConjCLM_bundle (fun _ _ ↦ by simp) u

/-- The distributional section `1 ⊗ v` has the singular support of `v`. -/
@[simp]
theorem singularSupport_oneTmulCLM (v : BundleDistribution I M F V 𝕜) :
    singularSupport I (oneTmulCLM v) = singularSupport I v := by
  rw [oneTmulCLM_eq_mapCLM]
  exact singularSupport_mapCLM _ contMDiff_realPartCLM_bundle (fun _ _ ↦ by simp) v

/-- Taking the real part does not enlarge the singular support of a distributional section. -/
theorem singularSupport_realPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    singularSupport I (realPartCLM u) ⊆ singularSupport I u := by
  rw [realPartCLM_eq_mapCLM]
  exact singularSupport_mapCLM_subset _ u

/-- Taking the imaginary part does not enlarge the singular support of a distributional section. -/
theorem singularSupport_imaginaryPartCLM_subset
    (u : BundleDistribution I M (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 𝕜) :
    singularSupport I (imaginaryPartCLM u) ⊆ singularSupport I u := by
  rw [imaginaryPartCLM_eq_mapCLM]
  exact singularSupport_mapCLM_subset _ u

end TauCeti.BundleDistribution
