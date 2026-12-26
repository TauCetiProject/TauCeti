/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Synge.SyngeMetricAux
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Proofs of the two Synge theorems

The core contradictions are proved in
`TauCeti.Geometry.Manifold.Riemannian.Synge.SyngeMetricAux`; this file installs the Riemannian
metric as a `MetricSpace` under the roadmap's hypotheses and applies them.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.Synge


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- **Synge's theorem, even dimension.** -/
theorem synge_final [ConnectedSpace M] [CompactSpace M] [TauCeti.Orientable I M]
    (heven : Even (Module.finrank ℝ E))
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u) :
    SimplyConnectedSpace M := by
  have : T3Space M := inferInstance
  have : PreconnectedSpace M := inferInstance
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have : IsRiemannianManifold I M := inferInstance
  by_contra hns
  exact false_of_not_simplyConnected_of_even (I := I) (M := M) heven hK hns

/-- **Synge's theorem, odd dimension.** -/
theorem synge_orientable_of_odd_final [ConnectedSpace M] [CompactSpace M]
    (hodd : Odd (Module.finrank ℝ E))
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u) :
    TauCeti.Orientable I M := by
  have : T3Space M := inferInstance
  have : PreconnectedSpace M := inferInstance
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have : IsRiemannianManifold I M := inferInstance
  by_contra hnotO
  exact false_of_not_orientable_of_odd (I := I) (M := M) hodd hK hnotO

end TauCeti.Manifold.Synge
