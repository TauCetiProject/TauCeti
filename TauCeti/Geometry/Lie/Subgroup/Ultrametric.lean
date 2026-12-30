/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.Pointwise.Stabilizer
import TauCeti.Geometry.Lie.Haar.Ultrametric
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Open subgroups in ultrametric Lie groups

The left translation formula for small chart balls makes them open subgroups.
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
    apply Subset.antisymm
    · simpa using MulAction.op_smul_set_stabilizer_subset (mem_of_mem_nhds hB)
    · rintro _ ⟨a, ha, rfl⟩
      apply MulAction.mem_stabilizer_iff.mpr
      exact (h a (closedBall_subset_closedBall hrs ha) r hrs).trans
        (congrArg _ (IsUltrametricDist.closedBall_eq_of_mem ha).symm)
  exact ⟨⟨_, Subgroup.isOpen_of_mem_nhds _ (heq.symm ▸ hB)⟩, heq⟩

end ModelWithCorners
