/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup
public import TauCeti.Geometry.Lie.Exponential.Units.Basic

/-!
# The exponential parametrization of a contraction subgroup

Conjugation sends each element into a neighborhood where the Cartan
chart applies. Conjugating the resulting exponential back gives a
global parametrization. In particular, the subgroup is connected.
-/

public section

open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)

open Set Filter TauCeti TauCeti.ContinuousAut
open scoped Topology

namespace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  {s : Eˣ} {H : Subgroup Eˣ}

local instance completeContractionAlgebra : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- A closed normalized subgroup of the contraction group is the exponential
image of its entire Lie algebra. -/
theorem subgroup_eq_exp_image (hc : IsClosed (H : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (H : Set Eˣ)) (h : H ≤ contractingSubgroup (conj s)) :
    (H : Set Eˣ) = TauCeti.expUnit '' (H.linearLieSubalgebra : Set E) := by
  ext g
  constructor
  · intro hg
    let a : H := ⟨g, hg⟩
    let D := H.normalizerConj ⟨s, hn⟩
    have ht : Tendsto (fun n ↦ D^[n] a) atTop (𝓝 1) := by
      rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
      simp only [D, Function.comp_def, coe_iterate_normalizerConj_apply, Subgroup.coe_one]
      exact mem_contractingSubgroup.mp (h hg)
    obtain ⟨n, x, hx, he⟩ := (ht.eventually (H.eventually_exists_expUnit_of_isClosed hc)).exists
    have hm := Subgroup.mem_linearLieSubalgebra_iff.mpr hx
    refine ⟨_, conj_mem_linearLieSubalgebra_of_mem_normalizer (inv_mem (pow_mem hn n)) hm, ?_⟩
    rw [expUnit_units_conj, he]
    simp only [D, coe_iterate_normalizerConj_apply, iterate_conj, a, inv_inv, inv_mul_cancel_left,
      inv_mul_cancel, mul_one, mul_assoc]
  · rintro ⟨x, hx, rfl⟩
    have he := (Subgroup.mem_linearLieAlgebra_iff.mp
      (Subgroup.mem_linearLieSubalgebra_iff.mp hx)) 1
    rwa [one_smul] at he

/-- Contraction forces connectedness of every closed normalized subgroup. -/
theorem connected_of_contracting (hc : IsClosed (H : Set Eˣ))
    (hn : s ∈ Subgroup.normalizer (H : Set Eˣ)) (h : H ≤ contractingSubgroup (conj s)) :
    ConnectedSpace H := by
  apply isConnected_iff_connectedSpace.mp
  rw [subgroup_eq_exp_image hc hn h]
  exact (H.linearLieSubalgebra.toSubmodule.convex.isConnected ⟨0,
    H.linearLieSubalgebra.zero_mem⟩).image _ TauCeti.continuous_expUnit.continuousOn

end Subgroup
