/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! # The free effective level-two action and its quotient covering -/

public section

open MulAction UpperHalfPlane
open scoped MatrixGroups

namespace UpperHalfPlane

/-- The effective level-two modular group `Γ(2) / {±I}`, realized inside `PSL(2, ℝ)`. -/
abbrev GammaTwoPSL : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma 2).map sl2zToPSL2R

/-- The intrinsic open modular curve `Y₂ = (Γ(2) / {±I}) ∖ ℍ`. -/
abbrev YTwo := orbitRel.Quotient GammaTwoPSL ℍ

/-- No conjugate of the modular generator `S` lies in the level-two principal subgroup. -/
theorem conjugate_S_not_mem_Gamma_two (γ : SL(2, ℤ)) :
    γ * ModularGroup.S * γ⁻¹ ∉ CongruenceSubgroup.Gamma 2 := by
  intro h
  have hS : ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
    simpa [mul_assoc] using (CongruenceSubgroup.Gamma_normal 2).conj_mem _ h γ⁻¹
  rw [CongruenceSubgroup.Gamma_mem] at hS
  revert hS
  decide

/-- No conjugate of `T⁻¹ * S` lies in the level-two principal subgroup. -/
theorem conjugate_T_inv_mul_S_not_mem_Gamma_two (γ : SL(2, ℤ)) :
    γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹ ∉ CongruenceSubgroup.Gamma 2 := by
  intro h
  have hTS : ModularGroup.T⁻¹ * ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
    simpa [mul_assoc] using (CongruenceSubgroup.Gamma_normal 2).conj_mem _ h γ⁻¹
  rw [CongruenceSubgroup.Gamma_mem] at hTS
  revert hTS
  decide

/-- The effective `Γ(2)` action on the upper half-plane is free. -/
theorem gammaTwoPSL_stabilizer_eq_bot (z : ℍ) :
    stabilizer GammaTwoPSL z = ⊥ := by
  rw [← Subgroup.card_eq_one]
  by_contra hcard
  rcases (CongruenceSubgroup.Gamma 2).exists_smul_eq_of_card_stabilizer_ne_one hcard with
    ⟨γ, rfl, htwo⟩ | ⟨γ, rfl, hthree⟩
  · rw [(CongruenceSubgroup.Gamma 2).card_stabilizer_map_smul_I,
      ite_eq_right (conjugate_S_not_mem_Gamma_two γ)] at htwo
    omega
  · rw [(CongruenceSubgroup.Gamma 2).card_stabilizer_map_smul_ρ,
      ite_eq_right (conjugate_T_inv_mul_S_not_mem_Gamma_two γ)] at hthree
    omega

/-- The effective level-two action on the upper half-plane is free, as needed for the
quotient orbit map to be a covering. -/
noncomputable instance gammaTwoPSLIsCancelSMul : IsCancelSMul GammaTwoPSL ℍ := by
  rw [isCancelSMul_iff_stabilizer_eq_bot]
  exact gammaTwoPSL_stabilizer_eq_bot

/-- The orbit projection `ℍ → Y₂` is the covering associated with the free effective
`Γ(2)`-action. -/
theorem yTwoIsQuotientCoveringMap :
    IsQuotientCoveringMap (Quotient.mk (orbitRel GammaTwoPSL ℍ)) GammaTwoPSL :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

end UpperHalfPlane
