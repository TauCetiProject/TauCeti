/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.FreeLoop
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.SampledSmoothApproximation
public import TauCeti.Geometry.Manifold.Topology

/-!
# Smooth noncontractible free loops

On a compact path-connected Riemannian manifold that is not simply connected, there is a smooth
free loop which is not freely homotopic to a constant loop. Without a given metric-space structure,
a compact connected Riemannian manifold is first equipped with its Riemannian distance.
-/

public section

open Bundle Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold

section Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- On a compact path-connected Riemannian manifold that is not simply connected, there is a
smooth free loop not freely homotopic to a constant loop. -/
theorem exists_smooth_noncontractible_loop_of_not_simplyConnectedSpace
    [PathConnectedSpace M] (h : ¬ SimplyConnectedSpace M) :
    ∃ γ : C(Circle, M), ContMDiff 𝓘(ℝ) I ∞ (γ ∘ Circle.exp) ∧
      γ ∉ TauCeti.contractibleLoops M := by
  obtain ⟨γ₀, hγ₀⟩ := TauCeti.exists_noncontractible_loop_of_not_simplyConnectedSpace (X := M) h
  obtain ⟨γ₁, hγ₁, hjoined⟩ := exists_smooth_loop_joined (I := I) (M := M) γ₀
  refine ⟨γ₁, hγ₁, ?_⟩
  intro hmem
  exact hγ₀ (TauCeti.pathComponent_subset_contractibleLoops hmem
    (mem_pathComponent_iff.mpr hjoined.symm))

end Metric

section Connected

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Without a chosen metric-space structure, a compact connected non-simply-connected Riemannian
manifold carries a smooth free loop not freely homotopic to a constant loop. This is the version
for a `T2Space` charted space needing only `ConnectedSpace` and `CompactSpace`. -/
theorem exists_smooth_noncontractible_loop_of_not_simplyConnectedSpace_of_connectedSpace
    [ConnectedSpace M] [CompactSpace M] (h : ¬ SimplyConnectedSpace M) :
    ∃ γ : C(Circle, M), ContMDiff 𝓘(ℝ) I ∞ (γ ∘ Circle.exp) ∧
      γ ∉ TauCeti.contractibleLoops M := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have : PathConnectedSpace M := I.pathConnectedSpace M
  exact exists_smooth_noncontractible_loop_of_not_simplyConnectedSpace (I := I) (M := M) h

end Connected

end TauCeti.Manifold
