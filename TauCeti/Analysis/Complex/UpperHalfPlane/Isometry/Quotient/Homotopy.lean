/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Topology.Covering.Quotient
import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Quotient
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.Covering.Homotopy.Basic

/-!
# Projective lifts of hyperbolic quotient isometries homotopic to the identity

The homotopy starting at the identity supplies a lift commuting with the subgroup action.
The based projective lift agrees with this lift at a chosen point. Uniqueness of covering
lifts and faithfulness of the projective action then place the projective lift in the
centralizer.
-/

public section

open UpperHalfPlane MulAction.orbitRel.Quotient
open scoped MatrixGroups

/-- An isometry of a hyperbolic quotient homotopic to the identity has a projective lift
centralizing the quotient subgroup. -/
theorem IsometryEquiv.exists_pgl_lift_mem_centralizer_of_homotopic_id
    {Γ : Subgroup PGL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : MulAction.orbitRel.Quotient Γ ℍ ≃ᵢ MulAction.orbitRel.Quotient Γ ℍ)
    (he : (ContinuousMap.ofClass e).Homotopic (ContinuousMap.id _)) :
    ∃ a ∈ Subgroup.centralizer (Γ : Set PGL(2, ℝ)), ∀ z : ℍ, ⟦a • z⟧ = e ⟦z⟧ := by
  have := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Γ) (X := ℍ)
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  obtain ⟨F, hF, hFsmul⟩ := hq.isCoveringMap.exists_equivariant_lift_of_homotopic_id
    (fun g z ↦ hq.map_smul g (e := z)) he
  obtain ⟨b, hb, hbI⟩ := e.exists_pgl_lift_smul_eq (hF UpperHalfPlane.I).symm
  have hLift : (fun z : ℍ ↦ b • z) = F :=
    hq.isCoveringMap.eq_of_comp_eq (continuous_const_smul b) F.continuous
      (funext fun z ↦ (hb z).trans (hF z).symm) UpperHalfPlane.I hbI
  refine ⟨b, Subgroup.mem_centralizer_iff.mpr fun g hg ↦ ?_, hb⟩
  apply eq_of_smul_eq_smul (α := ℍ)
  intro z
  rw [mul_smul g, mul_smul b, congr_fun hLift, congr_fun hLift]
  simpa only [Subgroup.smul_def] using (hFsmul ⟨g, hg⟩ z).symm
