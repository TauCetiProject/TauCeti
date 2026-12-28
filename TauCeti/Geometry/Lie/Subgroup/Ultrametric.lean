/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Geometry.Lie.Haar.Ultrametric
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ModelWithCorners.Boundaryless

/-!
# Open subgroups in ultrametric Lie groups

The left translation formula for small chart balls makes them open subgroups.
A chart on such a subgroup detects total disconnectedness at the identity.
-/

public section

open TauCeti Filter Set Metric Topology
open scoped ContDiff Pointwise

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ω G]

local notation "B" => fun r : ℝ ↦
  PartialEquiv.symm (extChartAt I (1 : G)) '' closedBall (extChartAt I (1 : G) 1) r

include I

variable [IsUltrametricDist E]

/-- In an ultrametric analytic Lie group, all sufficiently small closed chart balls
of positive radius around the identity are open subgroups. -/
theorem eventually_exists_openSubgroup_eq_extChartAt_symm_closedBall :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ U : OpenSubgroup G, (U : Set G) = B r := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ω
  obtain ⟨s, hs, -, h⟩ := TauCeti.Lie.exists_smul_image_extChartAt_symm_closedBall I G
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds hs)] with r hr hrs
  have hB : B r ∈ 𝓝 (1 : G) := extChartAt_symm_image_closedBall_mem_nhds hr
  have heq : (MulAction.stabilizer G (B r) : Set G) = B r := by
    ext g
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro hg
      have hg' := Set.smul_mem_smul_set (a := g) (mem_of_mem_nhds hB)
      rwa [hg, smul_eq_mul, mul_one] at hg'
    · rintro ⟨a, ha, rfl⟩
      exact (h a (closedBall_subset_closedBall hrs ha) r hrs).trans
        (congrArg _ (IsUltrametricDist.closedBall_eq_of_mem ha).symm)
  exact ⟨⟨_, Subgroup.isOpen_of_mem_nhds _ (heq.symm ▸ hB)⟩, heq⟩

/-- An analytic Lie group with an ultrametric model is totally disconnected. -/
theorem totallyDisconnectedSpace_of_isUltrametricDist : TotallyDisconnectedSpace G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ω
  obtain ⟨r, ⟨U, hU⟩, hr⟩ := ((eventually_exists_openSubgroup_eq_extChartAt_symm_closedBall
    I G).and (eventually_nhdsWithin_of_eventually_nhds (eventually_closedBall_subset
      (extChartAt_target_mem_nhds (I := I) (1 : G))))).exists
  have hs : (U : Set G) ⊆ (extChartAt I (1 : G)).source := by
    rw [hU]
    exact image_subset_iff.mpr fun _ ha ↦ (extChartAt I (1 : G)).map_target (hr ha)
  have : TotallyDisconnectedSpace U.toSubgroup := by
    rw [totallyDisconnectedSpace_iff]
    exact isTotallyDisconnected_of_image
      (continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_extChartAt (1 : G)).mono hs)).continuousOn
      ((extChartAt I (1 : G)).injOn.mono hs).injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  exact Subgroup.totallyDisconnectedSpace_of_isOpen (H := U.toSubgroup) U.isOpen

end ModelWithCorners
