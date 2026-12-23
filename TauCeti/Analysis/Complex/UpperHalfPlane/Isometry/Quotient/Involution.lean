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
# Based lifts of periodic hyperbolic quotient isometries

The based lifting theorem gives a projective lift fixing a specified point over
a fixed point of the quotient isometry. If the `n`th iterate of the quotient
isometry is the identity, then the `n`th power of the lift is a deck transformation
fixing that point. Freeness of the deck action forces this power to be the identity.
An involution is the case `n = 2`.
-/

public section

open UpperHalfPlane MulAction.orbitRel.Quotient
open scoped MatrixGroups

/-- If the `n`th iterate of a hyperbolic quotient isometry is the identity, then
it has a projective lift fixing any specified point over a fixed point and whose
`n`th power is the identity. -/
theorem IsometryEquiv.exists_pgl_lift_fixing_of_iterate_eq_id
    {Γ : Subgroup PGL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : MulAction.orbitRel.Quotient Γ ℍ ≃ᵢ MulAction.orbitRel.Quotient Γ ℍ)
    {n : ℕ} (he : e^[n] = id) {z₀ : ℍ} (hfix : e ⟦z₀⟧ = ⟦z₀⟧) :
    ∃ b : PGL(2, ℝ), (∀ z : ℍ, ⟦b • z⟧ = e ⟦z⟧) ∧ b • z₀ = z₀ ∧ b ^ n = 1 := by
  have := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Γ) (X := ℍ)
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  obtain ⟨b, hb, hb₀⟩ := e.exists_pgl_lift_smul_eq hfix
  refine ⟨b, hb, hb₀, ?_⟩
  have hsemiconj : Function.Semiconj (Quotient.mk (MulAction.orbitRel Γ ℍ)) (b • ·) e := hb
  have hpow_mem : b ^ n ∈ Γ := by
    rw [Γ.mem_iff_quotient_smul_eq hq.isCoveringMap]
    intro z
    simpa only [smul_iterate_apply, he, id_eq] using hsemiconj.iterate_right n z
  have hpow_fix : (⟨b ^ n, hpow_mem⟩ : Γ) • z₀ = z₀ := by
    simpa only [Subgroup.smul_def, Subgroup.coe_mk, smul_iterate_apply] using
      Function.iterate_fixed hb₀ n
  exact OneMemClass.coe_eq_one.mpr (IsCancelSMul.eq_one_of_smul hpow_fix)

/-- An involutive isometry of a hyperbolic quotient has a projective lift fixing any
specified point over a fixed point. The lift squares to the identity. -/
theorem IsometryEquiv.exists_pgl_lift_fixing_of_involutive
    {Γ : Subgroup PGL(2, ℝ)} [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (e : MulAction.orbitRel.Quotient Γ ℍ ≃ᵢ MulAction.orbitRel.Quotient Γ ℍ)
    (he : Function.Involutive e) {z₀ : ℍ} (hfix : e ⟦z₀⟧ = ⟦z₀⟧) :
    ∃ b : PGL(2, ℝ), (∀ z : ℍ, ⟦b • z⟧ = e ⟦z⟧) ∧ b • z₀ = z₀ ∧ b ^ 2 = 1 := by
  refine e.exists_pgl_lift_fixing_of_iterate_eq_id (n := 2) ?_ hfix
  rw [Function.iterate_succ _ 1, Function.iterate_one]
  exact he.comp_self
