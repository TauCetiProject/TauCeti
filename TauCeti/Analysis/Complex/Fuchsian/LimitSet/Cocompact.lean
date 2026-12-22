/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LimitSet
public import TauCeti.Topology.Algebra.GroupAction.Cocompact
import TauCeti.Topology.Algebra.GroupAction.Geometric
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Limit sets of cocompact Fuchsian actions

Every orbit of a cocompact action comes within bounded hyperbolic distance of all points in the
upper half-plane, so its ideal boundary is the entire ideal circle.

## Main results

* `Subgroup.limitSet_eq_univ_of_isCocompactAction` gives the full limit set for a cocompact
  `PSL(2, ℝ)` subgroup action.
* `Subgroup.limitSet_eq_univ_of_compactSpace_orbitRelQuotient` gives the same conclusion when
  the quotient by the image in `PGL(2, ℝ)` is compact.

## References

* The orbit approximation is inspired by the real and infinite cases of boundary convergence
  in lean-low-dimensional-topology.
  [Boundary convergence](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/CompactFuchsianBoundaryOrbits.lean#L109)
* Those proofs use `LiZhongQC.s27g_orbit_near` from Wu Xiaobin's 2026 Apache-2.0 formalization.
  [Vendored provenance](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/PROVENANCE.md)
-/

public section

open UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup TauCeti TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

variable (Γ : Subgroup PSL(2, ℝ))

/-- A subgroup acting cocompactly on the upper half-plane has full ideal limit set. -/
theorem limitSet_eq_univ_of_isCocompactAction (h : IsCocompactAction Γ ℍ) :
    Γ.limitSet = Set.univ := by
  obtain ⟨r, hr⟩ :=
    (isCoboundedAction_iff_exists_closedBall (G := Γ) UpperHalfPlane.I).mp h.isCoboundedAction
  rw [Γ.limitSet_eq_idealBoundary_orbit UpperHalfPlane.I]
  apply Set.eq_univ_of_univ_subset
  rw [← idealBoundary_univ]
  refine idealBoundary_subset_of_forall_exists_dist_le (C := r) ?_
  intro z _
  obtain ⟨γ, b, hb, rfl⟩ := hr z
  refine ⟨γ • UpperHalfPlane.I, MulAction.mem_orbit _ _, ?_⟩
  simpa only [dist_smul] using Metric.mem_closedBall.mp hb

/-- A subgroup has full ideal limit set if the upper half-plane quotient by its image in
`PGL(2, ℝ)` is compact. -/
theorem limitSet_eq_univ_of_compactSpace_orbitRelQuotient
    [CompactSpace (MulAction.orbitRel.Quotient (Γ.map toPGL) ℍ)] :
    Γ.limitSet = Set.univ := by
  apply Γ.limitSet_eq_univ_of_isCocompactAction
  obtain ⟨K, hK, hcover⟩ := (isCocompactAction_def (Γ.map toPGL) ℍ).mp
    (isCocompactAction_iff_compactSpace_orbitRelQuotient.mpr inferInstance)
  refine (isCocompactAction_def Γ ℍ).mpr ⟨K, hK, fun z ↦ ?_⟩
  obtain ⟨g, b, hb, hgb⟩ := hcover z
  obtain ⟨γ, rfl⟩ := toPGL.subgroupMap_surjective Γ g
  exact ⟨γ, b, hb, by
    simpa only [Subgroup.smul_def, MonoidHom.subgroupMap_apply_coe, UpperHalfPlane.toPGL_smul]
      using hgb⟩

end Subgroup
