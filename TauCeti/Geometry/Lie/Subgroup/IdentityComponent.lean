/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Topology.Algebra.Group.Connected

import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Manifold.Topology

/-!
# The identity component of a closed subgroup of a Lie group

By the closed-subgroup theorem, a closed subgroup `K` of a finite-dimensional real Lie group `G`
is itself a Lie group for the subspace topology, modelled on its Lie algebra
(`TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed`). So `K` is
locally path connected, and its identity component is open by `isOpen_connectedComponent`. When
`K` has finitely many components, its identity component is a characteristic subgroup of `K`,
preserved even by automorphisms that are not continuous
(`TauCeti.characteristic_connectedComponentOfOne`).

## Main results

* `Subgroup.isOpen_connectedComponentOfOne`: the identity component of a real Lie group is open.
* `Subgroup.locallyPathConnectedSpace_of_isClosed`: a closed subgroup of a finite-dimensional real
  Lie group is locally path connected.
* `Topology.IsClosedEmbedding.locallyPathConnectedSpace_of_lieGroup` gives local path
  connectedness for the source of a closed embedding into a finite-dimensional real Lie group.
* `Topology.IsClosedEmbedding.countable_quotient_connectedComponentOfOne` gives countability
  of the component group if the target is second countable.
* `Subgroup.characteristic_connectedComponentOfOne_of_isClosed`: the identity component of a
  closed subgroup with finitely many components is a characteristic subgroup.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd edition (2013), Theorem 20.12 (the
  closed-subgroup theorem).
-/

public section

open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

namespace Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
include I in
/-- The identity component of a real Lie group is open. -/
theorem isOpen_connectedComponentOfOne [IsTopologicalGroup G] :
    IsOpen (connectedComponentOfOne G : Set G) :=
  have := I.locallyPathConnectedSpace_of_chartedSpace G
  isOpen_connectedComponent

include I in
/-- A closed subgroup of a finite-dimensional real Lie group is locally path connected, being
locally homeomorphic to its Lie algebra by the closed-subgroup theorem. -/
theorem locallyPathConnectedSpace_of_isClosed (hK : IsClosed (K : Set G)) :
    LocallyPathConnectedSpace K := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hK
  let _ := d.chartedSpace
  exact ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace
    𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule) K

end Subgroup

open Topology

namespace Topology.IsClosedEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [Group L] [LieGroup I ∞ L]
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* L}

include I

/-- A closed embedding into a real Lie group gives local path connectedness. -/
theorem locallyPathConnectedSpace_of_lieGroup (hρ : IsClosedEmbedding ρ) :
    LocallyPathConnectedSpace G := by
  let e : G ≃ₜ ρ.range := hρ.isEmbedding.toHomeomorph
  have : LocallyPathConnectedSpace ρ.range :=
    Subgroup.locallyPathConnectedSpace_of_isClosed I (K := ρ.range) hρ.isClosed_range
  exact e.symm.locallyPathConnectedSpace

/-- If the ambient Lie group is second countable, the source has only countably
many components. -/
theorem countable_quotient_connectedComponentOfOne
    [SecondCountableTopology L] (hρ : IsClosedEmbedding ρ) :
    letI := topologicalGroup_of_lieGroup I ∞ (G := L)
    letI := hρ.isInducing.isTopologicalGroup ρ
    Countable (G ⧸ Subgroup.connectedComponentOfOne G) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := L)
  have := hρ.isInducing.isTopologicalGroup ρ
  have := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyPathConnectedSpace_of_lieGroup I
  infer_instance

end Topology.IsClosedEmbedding

namespace Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}

include I in
/-- The identity component of a closed subgroup of a finite-dimensional real Lie group with
finitely many components is a characteristic subgroup: every automorphism of the abstract group,
continuous or not, preserves it. -/
theorem characteristic_connectedComponentOfOne_of_isClosed [IsTopologicalGroup G]
    (hK : IsClosed (K : Set G)) [Finite (K ⧸ connectedComponentOfOne K)] :
    (connectedComponentOfOne K).Characteristic := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hK
  let _ := d.chartedSpace
  let _ := d.lieGroup
  exact TauCeti.characteristic_connectedComponentOfOne
    𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule)

end Subgroup
