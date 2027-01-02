/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Subgroup.Conjugation
import TauCeti.Geometry.Lie.Subgroup.Torus.Stabilizer

/-!
# Centralizers of elements of the Lie algebra of a compact connected group of units

Let `R` be a finite-dimensional real normed algebra and `U` a compact connected subgroup of `Rˣ`
with Lie algebra `𝔲 = {z | ∀ t, exp (t z) ∈ U}` (`Subgroup.linearLieAlgebra`). For `y ∈ 𝔲`, the
elements of `U` commuting with `y` form the stabilizer of `y` under the adjoint representation.
Adjoint stabilizers in compact connected Lie groups are connected
(`TauCeti.Lie.isConnected_stabilizer_adjointRepresentation`), so this is a connected group, whose
Lie algebra is the centralizer of `y` in `𝔲`. This file states the consequence used to pass from Lie
algebras to groups: an `x ∈ R` commuting with the centralizer of `y` in `𝔲` commutes with the
centralizer of `y` in `U`.

Connectedness of `U` is needed: the group `U` of the diagonal sign matrices in `GL₂(ℝ)` has Lie
algebra `0`, with which every `x` commutes, but only the diagonal matrices commute with `U`.

## Main results

* `Subgroup.commute_of_forall_linearLieAlgebra_commute`: the statement above.
-/

public section

noncomputable section

open Manifold

open scoped ContDiff Manifold

attribute [local instance] TauCeti.normedAlgebraRatOfReal

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]

local instance finiteDimensionalCompleteSpaceTorusCentralizer : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

/-- **Centralizers in a compact connected group of units.** Let `U` be a compact connected subgroup
of the units of a finite-dimensional real normed algebra, and `y` an element of its Lie algebra. If
`x` commutes with every element of the Lie algebra of `U` that commutes with `y`, then `x` commutes
with every element of `U` that commutes with `y`. -/
theorem commute_of_forall_linearLieAlgebra_commute {U : Subgroup Rˣ}
    (hU : IsCompact (U : Set Rˣ)) (hconn : IsConnected (U : Set Rˣ)) {x y : R}
    (hy : y ∈ U.linearLieAlgebra) (hxy : ∀ z ∈ U.linearLieAlgebra, Commute z y → Commute z x)
    {u : Rˣ} (hu : u ∈ U) (huy : Commute (u : R) y) : Commute (u : R) x := by
  -- `U` is a compact connected Lie group.
  let L := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) U).toSubmodule
  obtain ⟨d⟩ := TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
    (I := 𝓘(ℝ, R)) (K := U) hU.isClosed
  let _ : ChartedSpace L U := d.chartedSpace
  let _ : LieGroup 𝓘(ℝ, L) ∞ U := d.lieGroup
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hconn
  -- `t ↦ exp (t y)` is the one-parameter group of some `ξ` in the Lie algebra of `U`, and its
  -- centralizer `C` is the stabilizer of `ξ`, which is connected.
  let f : ContinuousMonoidHom (Multiplicative ℝ) U :=
    { toMonoidHom := (TauCeti.expUnitHom y : Multiplicative ℝ →* Rˣ).codRestrict U fun t ↦ by
        have h := mem_linearLieAlgebra_iff.1 hy t.toAdd
        rwa [← TauCeti.expUnitHom_apply] at h
      continuous_toFun := (TauCeti.expUnitHom y).continuous.subtype_mk _ }
  have hfy (t : ℝ) : ((f (Multiplicative.ofAdd t) : Rˣ) : R) = NormedSpace.exp (t • y) := by
    -- By definition the bundled `f` has the values of `expUnitHom y`.
    have h : ((f (Multiplicative.ofAdd t) : U) : Rˣ) =
      TauCeti.expUnitHom y (Multiplicative.ofAdd t) := rfl
    rw [h, TauCeti.expUnitHom_apply, TauCeti.expUnit_coe]
  obtain ⟨ξ, hξ⟩ := exists_eq_mulInvariantOneParameterSubgroup (I := 𝓘(ℝ, L)) f
  set C := (TauCeti.Lie.adjointRepresentation ℝ 𝓘(ℝ, L) U).stabilizer ξ with hCdef
  have hC : IsConnected (C : Set U) := TauCeti.Lie.isConnected_stabilizer_adjointRepresentation ξ
  rw [TauCeti.Lie.stabilizer_adjointRepresentation_eq_centralizer] at hCdef
  have hCy {v : U} : v ∈ C ↔ Commute ((v : Rˣ) : R) y := by
    rw [hCdef, mem_centralizer_iff, Set.forall_mem_range, ← TauCeti.forall_commute_exp_smul_iff]
    refine forall_congr' fun t ↦ ?_
    rw [← mulInvariantOneParameterSubgroup_eq_mulInvariantExp_smul, ← hξ, ← hfy, commute_iff_eq,
      eq_comm, Subtype.ext_iff, Units.ext_iff]
    simp
  have hCc : IsClosed ((C.map U.subtype : Subgroup Rˣ) : Set Rˣ) := by
    rw [coe_map, hCdef]
    exact ((Set.isClosed_centralizer _).isCompact.image continuous_subtypeVal).isClosed
  have hCconn : ConnectedSpace (C.map U.subtype) := by
    refine isConnected_iff_connectedSpace.1 ?_
    rw [coe_map]
    exact hC.image _ continuous_subtypeVal.continuousOn
  have h := conj_sub_mem_of_commutator_mem (x := x) (W := ⊥) hCc
    (le_ambientConnectedComponentOfOne le_rfl (mem_map.2 ⟨⟨u, hu⟩, hCy.2 huy, rfl⟩))
    (by simp) fun z hz ↦ ?_
  · rw [Submodule.mem_bot, sub_eq_zero] at h
    exact (Units.mul_inv_eq_iff_eq_mul _).1 h
  · have hz' := mem_linearLieAlgebra_iff.1 (mem_linearLieSubalgebra_iff.1 hz)
    rw [Submodule.mem_bot, sub_eq_zero]
    refine hxy z (mem_linearLieAlgebra_iff.2 fun t ↦ map_subtype_le _ (hz' t))
      (TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ ?_).symm
    obtain ⟨v, hv, hvz⟩ := mem_map.1 (hz' t)
    have h := hCy.1 hv
    rw [← subtype_apply, hvz, TauCeti.expUnit_coe] at h
    exact h.symm

end Subgroup
