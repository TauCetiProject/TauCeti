/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.Orbits
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Diamond.Basic

/-!
# The kernel of the analytic diamond action

On the upper half-plane quotient by Γ₁(N), precisely the units ±1 act trivially.
The class of any point of the open fundamental domain already detects this
(`TauCeti.units_smul_gamma1Quotient_mk_eq_self_iff_of_mem_fdo`).
Consequently two diamonds agree on the curve exactly when their indices agree up to sign.
-/

public section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Modular

namespace TauCeti

variable (N : ℕ)

/-- The diamond of `-1` acts trivially on Γ₁(N) ∖ ℍ, since `-1 ∈ SL(2, ℤ)` acts trivially on ℍ. -/
@[simp]
theorem gamma1QuotientDiamond_neg_one :
    gamma1QuotientDiamond N (X := ℍ) (-1) = 1 := by
  rw [← Gamma0Map_toHomUnits_negOne]
  ext q
  induction q using Quotient.inductionOn with
  | _ z =>
    rw [gamma1QuotientDiamond_apply_mk, Gamma0.coe_negOne, ModularGroup.SL_neg_smul,
      one_smul, Equiv.Perm.one_apply]

/-- The unit `-1` acts trivially on Γ₁(N) ∖ ℍ. -/
@[simp]
theorem neg_one_smul_gamma1Quotient (q : MulAction.orbitRel.Quotient (Gamma1 N) ℍ) :
    (-1 : (ZMod N)ˣ) • q = q := by
  rw [← gamma1QuotientDiamond_apply, gamma1QuotientDiamond_neg_one, Equiv.Perm.one_apply]

/-- A diamond fixes the class in Γ₁(N) ∖ ℍ of a point of the open fundamental domain exactly
when its index is a sign. -/
theorem units_smul_gamma1Quotient_mk_eq_self_iff_of_mem_fdo {z : ℍ} (hz : z ∈ 𝒟ᵒ) (d : (ZMod N)ˣ) :
    d • (⟦z⟧ : MulAction.orbitRel.Quotient (Gamma1 N) ℍ) = ⟦z⟧ ↔ d = 1 ∨ d = -1 := by
  constructor
  · intro h
    obtain ⟨γ, hγ, hfix⟩ := (units_smul_gamma1Quotient_mk_eq_self_iff N d z).mp h
    rw [← hγ]
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz (hfix.symm ▸ hz) with hp | hm
    · left
      rw [show γ = 1 from Subtype.ext hp, map_one]
    · right
      rw [show γ = Gamma0.negOne N from
        Subtype.ext (hm.trans (Gamma0.coe_negOne N).symm), Gamma0Map_toHomUnits_negOne]
  · rintro (rfl | rfl)
    · exact one_smul _ _
    · exact neg_one_smul_gamma1Quotient N _

/-- The kernel of the diamond action on Γ₁(N) ∖ ℍ consists of the two signs, which may coincide. -/
theorem gamma1QuotientDiamond_eq_one_iff (d : (ZMod N)ˣ) :
    gamma1QuotientDiamond N (X := ℍ) d = 1 ↔ d = 1 ∨ d = -1 := by
  refine ⟨fun h ↦
    (units_smul_gamma1Quotient_mk_eq_self_iff_of_mem_fdo N ModularGroup.twoI_mem_fdo d).mp ?_, ?_⟩
  · rw [← gamma1QuotientDiamond_apply, h, Equiv.Perm.one_apply]
  · rintro (rfl | rfl)
    · exact map_one _
    · exact gamma1QuotientDiamond_neg_one N

/-- Two diamond operators on the analytic curve agree exactly up to sign in their indices. -/
theorem gamma1QuotientDiamond_eq_iff (a b : (ZMod N)ˣ) :
    gamma1QuotientDiamond N (X := ℍ) a = gamma1QuotientDiamond N b ↔ a = b ∨ a = -b := by
  rw [← div_eq_one, ← map_div, gamma1QuotientDiamond_eq_one_iff, div_eq_one, div_eq_mul_inv,
    mul_inv_eq_iff_eq_mul, neg_one_mul]

end TauCeti
