/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.Quotient
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Covering.SimplyConnected
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Smooth quotients with simply connected orbit space

A free properly discontinuous smooth action on a path-connected manifold
has a diffeomorphic orbit projection when the orbit space is simply connected.

## References

* A. Hatcher, *Algebraic Topology*, §1.3 (the covering-space argument).
-/

public noncomputable section

open MulAction
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [LocallyCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M]
  [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M] [ContMDiffConstSMul I n G M]
  [IsManifold I n M] [PathConnectedSpace M] [SimplyConnectedSpace (orbitRel.Quotient G M)]

/-- For a free, properly discontinuous smooth action on a path-connected Hausdorff,
locally compact manifold with simply connected orbit space, the orbit projection is a
diffeomorphism. -/
def quotientDiffeomorphOfSimplyConnectedSpace :
    M ≃ₘ^n⟮I, I⟯ orbitRel.Quotient G M :=
  (isLocalDiffeomorph_quotientMk (G := G)).diffeomorphOfBijective
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := G) (E := M)).isCoveringMap.isHomeomorph.bijective

/-- The diffeomorphism sends each point to its orbit. -/
@[simp]
theorem quotientDiffeomorphOfSimplyConnectedSpace_apply (x : M) :
    quotientDiffeomorphOfSimplyConnectedSpace (I := I) (n := n) (G := G) x =
      Quotient.mk (orbitRel G M) x := by
  unfold quotientDiffeomorphOfSimplyConnectedSpace
  exact congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) x

/-- The inverse orbit diffeomorphism sends the orbit of a point back to that point. -/
@[simp]
theorem quotientDiffeomorphOfSimplyConnectedSpace_symm_apply_mk (x : M) :
    (quotientDiffeomorphOfSimplyConnectedSpace (I := I) (n := n) (G := G)).symm
      (Quotient.mk (orbitRel G M) x) = x := by
  rw [← quotientDiffeomorphOfSimplyConnectedSpace_apply (I := I) (n := n) (G := G) x,
    Diffeomorph.symm_apply_apply]

end TauCeti
