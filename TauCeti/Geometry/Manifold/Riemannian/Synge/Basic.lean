/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.Riemannian.Synge.MetricCore
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Synge's theorem

This file states the even-dimensional Synge theorem and its odd-dimensional orientability
consequence for compact connected Riemannian manifolds of positive sectional curvature.

The proof route is: a noncontractible (respectively orientation-reversing) free loop has a
length-minimizing representative, whose periodic lift is an all-time smooth closed geodesic
(`Geodesic/FreeLoop/ClosedGeodesic.lean`); the fixed-normal parallel field supplied by the
closed-geodesic holonomy (`Riemannian.Geodesic.FixedNormal`, `Riemannian.Geodesic.Holonomy`) and
the negative second variation of length (`Riemannian.SecondVariation.ClosedGeodesic`) then
contradicts minimality (`MetricCore.lean`); this file installs the Riemannian metric and applies
the contradiction.  This is the free-loop minimizer route to Synge's theorem, following Bishop's
Theorem 7.9 for the even case and Problem 7.11 for the odd-dimensional orientability consequence.

The two headline statements are `TauCeti.Manifold.synge` and
`TauCeti.Manifold.synge_orientable_of_odd`. The final contradictions are in
`TauCeti.Manifold.Synge`, the local-replacement and closed-geodesic results are in
`TauCeti.Manifold`, and the general free-loop API is in `TauCeti`.

## References

* J. L. Synge, *On the connectivity of spaces of positive curvature*, Quart. J. Math. Oxford
  Ser. **7** (1936), 316–320.
* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, Theorem 7.9 (even dimension) and
  Problem 7.11 (odd-dimensional orientability).
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Ch. 9, §3, Corollary 3.10 (Synge's
  theorem, deduced there from Weinstein's Theorem 3.7).
* P. Petersen, *Riemannian Geometry*, 3rd ed., Springer 2016, §6.3.2.
-/

public section

open Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- **Synge's theorem, even dimension.** A compact connected orientable Riemannian manifold
of even dimension with positive sectional curvature is simply connected. -/
theorem synge [ConnectedSpace M] [CompactSpace M] [TauCeti.Orientable I M]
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
  exact TauCeti.Manifold.Synge.false_of_not_simplyConnected_of_even (I := I) (M := M) heven hK hns

/-- **Synge's theorem, odd dimension.** A compact connected Riemannian manifold of odd
dimension with positive sectional curvature is orientable. -/
theorem synge_orientable_of_odd [ConnectedSpace M] [CompactSpace M]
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
  exact TauCeti.Manifold.Synge.false_of_not_orientable_of_odd (I := I) (M := M) hodd hK hnotO

end TauCeti.Manifold

end
