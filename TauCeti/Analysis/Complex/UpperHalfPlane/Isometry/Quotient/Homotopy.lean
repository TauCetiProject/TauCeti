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
import TauCeti.Topology.Covering.Homotopy

/-!
# Projective lifts of hyperbolic quotient isometries homotopic to the identity

The homotopy starting at the identity supplies a lift commuting with the subgroup action.
An existing projective lift can be translated within one fibre to agree with this lift at a
point. The uniqueness of covering lifts and faithfulness of the projective action then place
the adjusted projective lift in the centralizer.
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
  obtain ⟨a, ha, _, _⟩ := e.exists_pgl_lift
  obtain ⟨d, hd⟩ := hq.apply_eq_iff_mem_orbit.mp
    ((hF UpperHalfPlane.I).trans (ha UpperHalfPlane.I).symm)
  set b := (d : PGL(2, ℝ)) * a with hb_def
  have hb_smul (z : ℍ) : b • z = d • (a • z) := by
    rw [hb_def, mul_smul, Subgroup.smul_def]
  have hb (z : ℍ) : ⟦b • z⟧ = e ⟦z⟧ := by
    rw [hb_smul, hq.map_smul, ha]
  have hLift : (fun z : ℍ ↦ b • z) = F :=
    hq.isCoveringMap.eq_of_comp_eq (continuous_const_smul b) F.continuous
      (funext fun z ↦ (hb z).trans (hF z).symm) UpperHalfPlane.I ((hb_smul _).trans hd)
  refine ⟨b, Subgroup.mem_centralizer_iff.mpr fun g hg ↦ ?_, hb⟩
  apply eq_of_smul_eq_smul (α := ℍ)
  intro z
  rw [mul_smul g, mul_smul b, congr_fun hLift, congr_fun hLift]
  simpa only [Subgroup.smul_def] using (hFsmul ⟨g, hg⟩ z).symm
