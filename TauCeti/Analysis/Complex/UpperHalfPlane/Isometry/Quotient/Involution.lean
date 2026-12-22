/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Quotient
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Topology.Covering.Quotient
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.Covering.Quotient.Lift

/-!
# Based lifts of hyperbolic quotient involutions

A projective lift of an involutive quotient isometry can be adjusted by a deck
transformation to fix a specified point over a fixed point. Its square acts
trivially on the quotient and fixes that point, so freeness of the deck action
forces the square to be the identity.

The deck adjustment follows
`HyperbolicSurfaceModel.exists_originalAnticonformal_isometricLift_fixed` in
shuxuezhuyi's lean-low-dimensional-topology.
[Source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalAnticonformalFixedPointLift.lean#L28)
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

open UpperHalfPlane MulAction.orbitRel.Quotient
open scoped MatrixGroups

/-- An involutive isometry of a hyperbolic quotient has a projective lift fixing any
specified point over a fixed point. The lift squares to the identity. -/
theorem IsometryEquiv.exists_pgl_lift_fixing_of_involutive
    {Γ : Subgroup PGL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : MulAction.orbitRel.Quotient Γ ℍ ≃ᵢ MulAction.orbitRel.Quotient Γ ℍ)
    (he : Function.Involutive e) {z₀ : ℍ} (hfix : e ⟦z₀⟧ = ⟦z₀⟧) :
    ∃ b : PGL(2, ℝ), (∀ z : ℍ, ⟦b • z⟧ = e ⟦z⟧) ∧ b • z₀ = z₀ ∧ b ^ 2 = 1 := by
  have := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Γ) (X := ℍ)
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  obtain ⟨a, ha, _, _⟩ := e.exists_pgl_lift
  obtain ⟨d, hd⟩ := hq.apply_eq_iff_mem_orbit.mp ((ha z₀).trans hfix).symm
  set b := (d : PGL(2, ℝ)) * a with hb_def
  have hb_smul (z : ℍ) : b • z = d • (a • z) := by
    rw [hb_def, mul_smul, Subgroup.smul_def]
  have hb (z : ℍ) : ⟦b • z⟧ = e ⟦z⟧ := by
    rw [hb_smul, hq.map_smul, ha]
  have hb₀ : b • z₀ = z₀ := (hb_smul z₀).trans hd
  refine ⟨b, hb, hb₀, ?_⟩
  have hb_sq_mem : b ^ 2 ∈ Γ := by
    rw [Γ.mem_iff_quotient_smul_eq hq.isCoveringMap]
    intro z
    rw [pow_two, mul_smul, hb, hb]
    exact he _
  have hb_sq_fixed : (⟨b ^ 2, hb_sq_mem⟩ : Γ) • z₀ = z₀ := by
    rw [Subgroup.smul_def, Subgroup.coe_mk, pow_two, mul_smul, hb₀, hb₀]
  exact OneMemClass.coe_eq_one.mpr (IsCancelSMul.eq_one_of_smul hb_sq_fixed)
