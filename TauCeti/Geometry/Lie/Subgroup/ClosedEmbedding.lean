/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.IdentityComponent

/-!
# Components of groups with a closed embedding into a real Lie group

A group with a closed embedding into a finite-dimensional real Lie group is locally
path connected. Its component group is discrete and, for a second-countable target,
countable. The source needs no choice of smooth structure. This applies to closed
subgroups in a faithful closed matrix representation by restricting the representation.

The proof transports `Subgroup.locallyPathConnectedSpace_of_isClosed` from the image
to the source. The component group argument only uses local connectedness.
-/

public section

open Topology
open scoped ContDiff

namespace QuotientGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The quotient by the identity component is discrete in a locally connected group. -/
instance instDiscreteTopologyConnectedComponentOfOne [LocallyConnectedSpace G] :
    DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
  QuotientGroup.discreteTopology isOpen_connectedComponent

/-- A separable locally connected group has countably many components. -/
theorem countable_quotient_connectedComponentOfOne [LocallyConnectedSpace G]
    [TopologicalSpace.SeparableSpace G] :
    Countable (G ⧸ Subgroup.connectedComponentOfOne G) :=
  TopologicalSpace.separableSpace_iff_countable.mp
    (isQuotientMap_mk (Subgroup.connectedComponentOfOne G)).separableSpace

end QuotientGroup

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
theorem countable_quotient_connectedComponentOfOne [IsTopologicalGroup G]
    [SecondCountableTopology L] (hρ : IsClosedEmbedding ρ) :
    Countable (G ⧸ Subgroup.connectedComponentOfOne G) := by
  have := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyPathConnectedSpace_of_lieGroup I
  exact QuotientGroup.countable_quotient_connectedComponentOfOne G

end Topology.IsClosedEmbedding
