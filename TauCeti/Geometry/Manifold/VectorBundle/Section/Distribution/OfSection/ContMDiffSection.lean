/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Smooth sections as a subspace of the distributional sections

Let `W` be a smooth real vector bundle of finite rank over a manifold `M` without boundary. A smooth
section `u` of `W` has a distributional section `φ ↦ ∫ φ(u)`
(`TauCeti.BundleDistribution.ofSection`). This file bundles `u ↦ ofSection u` as a linear map
`TauCeti.BundleDistribution.ofContMDiffSection` from the smooth sections of `W` to its
distributional sections. It is injective, and its range consists of the distributional sections with
empty singular support. This is the form in which the smooth sections are compared with the
solutions of an elliptic equation by linear algebra, for instance through
`LinearMap.index_eq_of_regularity`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff CompactConvergenceCLM

namespace TauCeti.BundleDistribution

section NormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

variable (I G W) in
/-- The linear map sending a smooth section of `W` to its distributional section. -/
def ofContMDiffSection : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] BundleDistribution I M G W where
  toFun u := ofSection I G u
  map_add' u v := ofSection_add (u.contMDiff.continuous.locallyIntegrableSection I)
    (v.contMDiff.continuous.locallyIntegrableSection I)
  map_smul' a u := ofSection_smul u a

@[simp]
theorem ofContMDiffSection_apply (u : Cₛ^∞⟮I; G, W⟯) :
    ofContMDiffSection I G W u = ofSection I G u :=
  (rfl)

end NormedSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- A smooth section is determined by its distributional section. -/
theorem ofContMDiffSection_injective : Function.Injective (ofContMDiffSection I G W) :=
  fun u v h ↦ ContMDiffSection.ext <| congrFun <| ofSection_injective_of_continuous
    u.contMDiff.continuous v.contMDiff.continuous (by simpa only [ofContMDiffSection_apply] using h)

/-- The distributional sections given by smooth sections are those with empty singular support. -/
theorem mem_range_ofContMDiffSection_iff {T : BundleDistribution I M G W} :
    T ∈ LinearMap.range (ofContMDiffSection I G W) ↔ BundleTest.singularSupport I T = ∅ := by
  rw [singularSupport_eq_empty_iff_exists_contMDiffSection]
  exact exists_congr fun u ↦ by rw [ofContMDiffSection_apply, eq_comm]

end TauCeti.BundleDistribution
