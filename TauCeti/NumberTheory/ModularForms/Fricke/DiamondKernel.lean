/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Modular
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond

/-!
# The kernel of the analytic diamond action

On the upper half-plane quotient by Γ₁(N), precisely the units ±1 act trivially.
Consequently two diamonds agree on the curve exactly when their indices agree up to sign.
-/

public section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Modular

namespace TauCeti

variable (N : ℕ)

/-- The kernel of the diamond action on Γ₁(N) ∖ ℍ consists of the two signs, which may coincide. -/
theorem gamma1QuotientDiamond_eq_one_iff (d : (ZMod N)ˣ) :
    gamma1QuotientDiamond N (X := ℍ) d = 1 ↔ d = 1 ∨ d = -1 := by
  constructor
  · obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
    intro h
    let z : ℍ := ⟨2 * Complex.I, by simp⟩
    have hz : z ∈ 𝒟ᵒ := by
      refine ⟨?_, ?_⟩ <;> norm_num [z, Complex.normSq_apply, UpperHalfPlane.re]
    have he := gamma1QuotientDiamond_apply_mk N γ z
    rw [h, Equiv.Perm.one_apply] at he
    obtain ⟨δ, hδ⟩ :=
      MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact he))
    let δ' := Subgroup.inclusion (Gamma1_le_Gamma0 N) δ
    have hfix : ((δ' * γ : Gamma0 N) : SL(2, ℤ)) • z = z := by
      rw [Subgroup.coe_mul, mul_smul]
      simpa only [δ', Subgroup.coe_inclusion, Subgroup.smul_def] using hδ
    have hd : (Gamma0Map N).toHomUnits (δ' * γ) = (Gamma0Map N).toHomUnits γ := by
      rw [map_mul, (mem_Gamma1_iff_toHomUnits_eq_one δ').mp δ.property, one_mul]
    rw [← hd]
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz (hfix.symm ▸ hz) with hp | hm
    · left
      rw [show δ' * γ = 1 from Subtype.ext hp, map_one]
    · right
      rw [show δ' * γ = Gamma0.negOne N from
        Subtype.ext (hm.trans (Gamma0.coe_negOne N).symm), Gamma0Map_toHomUnits_negOne]
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [← Gamma0Map_toHomUnits_negOne]
      ext q
      induction q using Quotient.inductionOn with
      | _ z =>
        rw [gamma1QuotientDiamond_apply_mk, Gamma0.coe_negOne, ModularGroup.SL_neg_smul,
          one_smul, Equiv.Perm.one_apply]

/-- Two diamond operators on the analytic curve agree exactly up to sign in their indices. -/
theorem gamma1QuotientDiamond_eq_iff (a b : (ZMod N)ˣ) :
    gamma1QuotientDiamond N (X := ℍ) a = gamma1QuotientDiamond N b ↔ a = b ∨ a = -b := by
  rw [← div_eq_one, ← map_div, gamma1QuotientDiamond_eq_one_iff, div_eq_one, div_eq_mul_inv,
    mul_inv_eq_iff_eq_mul, neg_one_mul]

end TauCeti
