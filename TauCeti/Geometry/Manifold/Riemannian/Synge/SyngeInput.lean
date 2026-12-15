/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Synge.NonSimplyConnectedLoop
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Topology

/-!
# Smooth noncontractible loops under the Synge hypotheses

The roadmap's Synge statement does not assume a metric-space structure. From the Riemannian
bundle and a compact connected manifold topology we install the Riemannian distance as a metric and
then produce a smooth free loop which is not freely homotopic to a constant loop.
-/

public section

open Bundle Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold.Synge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Under the topological and Riemannian hypotheses of Synge's theorem, a non-simply-connected
compact connected manifold carries a smooth free loop which is not freely contractible. -/
theorem exists_smooth_noncontractible_loop_of_not_simplyConnected_synge
    [ConnectedSpace M] [CompactSpace M] (h : ¬ SimplyConnectedSpace M) :
    ∃ γ : C(Circle, M), ContMDiff 𝓘(ℝ) I ∞ (γ ∘ Circle.exp) ∧
      γ ∉ TauCeti.contractibleLoops M := by
  have : T3Space M := inferInstance
  have : PreconnectedSpace M := inferInstance
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have : IsRiemannianManifold I M := inferInstance
  have : PathConnectedSpace M := I.pathConnectedSpace M
  exact exists_smooth_noncontractible_loop_of_not_simplyConnected (I := I) (M := M) h

end TauCeti.Manifold.Synge

