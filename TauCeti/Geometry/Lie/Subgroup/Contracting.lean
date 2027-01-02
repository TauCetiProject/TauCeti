/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup

/-!
# Exponential images of contracting subgroups

Let `K` be a closed subgroup of a finite-dimensional real Lie group. Suppose that `s`
normalizes `K` and that conjugation by `s` contracts every element of `K` to the identity.
Then `IsClosed.coe_eq_image_lieExp_of_le_contractingSubgroup` identifies `K` with the
exponential image of its Lie algebra. Thus `K` is connected
(`ModelWithCorners.connectedSpace_of_le_contractingSubgroup`). For algebra units,
`IsClosed.coe_eq_image_expUnit_of_le_contractingSubgroup` gives the same formula in the
ambient algebra.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over
  local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
  In the real case the contraction argument identifies the expanding part of the stabilizer
  with a connected subgroup. We use a local exponential chart to prove this step.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)
open Set Filter TauCeti TauCeti.Lie TauCeti.ContinuousAut
open scoped Topology ContDiff Manifold

namespace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {s : Eˣ}

/-- The exponential of any contracting vector is a contracting group element. -/
theorem expUnit_mem_contractingSubgroup {x : E}
    (h : Tendsto (fun n ↦ (Units.conjLinear ℝ s)^[n] x) atTop (𝓝 0)) :
    TauCeti.expUnit x ∈ contractingSubgroup (conj s) := by
  have he := (TauCeti.continuous_expUnit.tendsto _).comp h
  have hs : Function.Semiconj TauCeti.expUnit (Units.conjLinear ℝ s) (conj s) :=
    fun v ↦ (TauCeti.expUnit_conjLinear s v).trans (conj_apply s _).symm
  simp only [Function.comp_def, (fun n ↦ hs.iterate_right n x),
    TauCeti.expUnit_zero] at he
  exact mem_contractingSubgroup.mpr he

end TauCeti

namespace TauCeti.Lie

open Subgroup

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] {s : G} {K : Subgroup G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- A closed subgroup normalized by `s` and contained in the contraction group of conjugation
by `s` is the exponential image of its Lie algebra. -/
theorem _root_.IsClosed.coe_eq_image_lieExp_of_le_contractingSubgroup (hc : IsClosed (K : Set G))
    (hn : s ∈ Subgroup.normalizer (K : Set G))
    (h : K ≤ contractingSubgroup (TauCeti.ContinuousAut.conj s)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    (K : Set G) = lieExp (I := I) '' (lieSubalgebraOfSubgroup (I := I) K : Set _) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  ext g
  constructor
  · intro hg
    obtain ⟨U, hU, he⟩ :=
      exists_mem_nhds_one_iff_exists_mem_lieSubalgebraOfSubgroup_and_lieExp_eq_of_isClosed
        (I := I) hc
    let a : K := ⟨g, hg⟩
    let D := K.normalizerConj ⟨s, hn⟩
    have ht : Tendsto (fun n ↦ (D^[n] a).val) atTop (𝓝 1) := by
      simp only [D, coe_iterate_normalizerConj_apply]
      exact mem_contractingSubgroup.mp (h hg)
    obtain ⟨n, hu⟩ := (ht.eventually hU).exists
    obtain ⟨X, hx, hX⟩ := (he _ hu).mp (D^[n] a).property
    refine ⟨_, Ad_mem_lieSubalgebraOfSubgroup (inv_mem (pow_mem hn n)) hx, ?_⟩
    rw [← conj_lieExp, hX]
    simp only [D, coe_iterate_normalizerConj_apply, iterate_conj, a, inv_inv, inv_mul_cancel_left,
      inv_mul_cancel, mul_one, mul_assoc]
  · rintro ⟨X, hx, rfl⟩
    exact lieExp_mem_of_mem_lieSubalgebraOfSubgroup hc hx

/-- A closed subgroup normalized by `s` and contained in the contraction group of conjugation
by `s` is connected. -/
theorem _root_.ModelWithCorners.connectedSpace_of_le_contractingSubgroup
    (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (hc : IsClosed (K : Set G)) (hn : s ∈ Subgroup.normalizer (K : Set G))
    (h : K ≤ contractingSubgroup (TauCeti.ContinuousAut.conj s)) : ConnectedSpace K := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  apply isConnected_iff_connectedSpace.mp
  rw [hc.coe_eq_image_lieExp_of_le_contractingSubgroup (I := I) hn h]
  let L := lieSubalgebraOfSubgroup (I := I) K
  exact (L.toSubmodule.convex.isConnected ⟨0, L.zero_mem⟩).image _
    contMDiff_lieExp.continuous.continuousOn

end LieGroup

end TauCeti.Lie

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {s : Eˣ} {H : Subgroup Eˣ}

attribute [local instance] finiteDimensionalCompleteSpaceLinearLieAlgebra

/-- A closed subgroup of `Eˣ` normalized by `s` and contained in the contraction group of
conjugation by `s` is the image of its linear Lie algebra under `expUnit`. -/
theorem _root_.IsClosed.coe_eq_image_expUnit_of_le_contractingSubgroup (hc : IsClosed (H : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (H : Set Eˣ)) (h : H ≤ contractingSubgroup (conj s)) :
    (H : Set Eˣ) = TauCeti.expUnit '' (H.linearLieSubalgebra : Set E) := by
  refine (hc.coe_eq_image_lieExp_of_le_contractingSubgroup (I := 𝓘(ℝ, E)) hn h).trans ?_
  let L := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) H
  have hmap : (L.map (unitsLieAlgebraLieEquiv (R := E)).toLieHom : Set E) =
      (unitsLieAlgebraLieEquiv (R := E)).toLieHom '' (L : Set _) :=
    Set.ext fun x ↦ LieSubalgebra.mem_map _ _ x
  rw [linearLieSubalgebra_eq_map, hmap, LieEquiv.coe_toLieHom, Set.image_image]
  apply Set.image_congr
  intro X _
  rw [unitsLieAlgebraLieEquiv_apply, lieExp_eq_expUnit]

end Subgroup
