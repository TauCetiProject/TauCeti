/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Basic
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder

/-!
# Residue units at a product of moduli

For coprime finite parts the Chinese remainder isomorphism splits the residue units
of a product into two factors. Extending a unit by one in the second factor commutes
with reduction in the first factor and admits a nonzero simultaneous lift.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔮 𝔣 𝔯 : Modulus K}

namespace IsCoprime

variable (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart)

/-- The Chinese remainder isomorphism on the finite parts of two moduli. -/
private def finitePartMulEquiv (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    𝓞 K ⧸ (𝔮 * 𝔣).finitePart ≃+* (𝓞 K ⧸ 𝔮.finitePart) × (𝓞 K ⧸ 𝔣.finitePart) :=
  (Ideal.quotEquivOfEq (Modulus.mul_finitePart 𝔮 𝔣)).trans
    (Ideal.quotientMulEquivQuotientProd _ _ hc)

/-- The Chinese remainder isomorphism on residue units. -/
def finiteUnitsMulEquiv (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ ≃* (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ :=
  (Units.mapEquiv hc.finitePartMulEquiv.toMulEquiv).trans MulEquiv.prodUnits

theorem finiteUnitsMulEquiv_apply (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    finiteUnitsMulEquiv hc u =
      (finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 u,
       finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 u) := by
  apply Prod.ext <;> apply Units.ext <;>
    simp [finiteUnitsMulEquiv, finitePartMulEquiv, MulEquiv.prodUnits, coe_finiteUnitsMap,
      Ideal.quotEquivOfEq_eq_factor]

@[simp] theorem finiteUnitsMulEquiv_neg_one : hc.finiteUnitsMulEquiv (-1) = (-1, -1) := by
  simp [finiteUnitsMulEquiv_apply]

@[simp] theorem fst_finiteUnitsMulEquiv (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    (finiteUnitsMulEquiv hc u).1 = finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 u := by
  rw [finiteUnitsMulEquiv_apply]

@[simp] theorem snd_finiteUnitsMulEquiv (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    (finiteUnitsMulEquiv hc u).2 = finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 u := by
  rw [finiteUnitsMulEquiv_apply]

@[simp] theorem finiteUnitsMap_finiteUnitsMulEquiv_symm_left
    (x : (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1
      ((finiteUnitsMulEquiv hc).symm x) = x.1 := by
  simpa only [finiteUnitsMulEquiv_apply] using
    congrArg Prod.fst ((finiteUnitsMulEquiv hc).apply_symm_apply x)

@[simp] theorem finiteUnitsMap_finiteUnitsMulEquiv_symm_right
    (x : (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1
      ((finiteUnitsMulEquiv hc).symm x) = x.2 := by
  simpa only [finiteUnitsMulEquiv_apply] using
    congrArg Prod.snd ((finiteUnitsMulEquiv hc).apply_symm_apply x)

/-- Extend a residue unit by one at the coprime factor. -/
def extendResidueUnit (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    (𝓞 K ⧸ 𝔮.finitePart)ˣ →* (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ :=
  (finiteUnitsMulEquiv hc).symm.toMonoidHom.comp (MonoidHom.inl _ _)

theorem extendResidueUnit_apply (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    extendResidueUnit hc u = (finiteUnitsMulEquiv hc).symm (u, 1) := by
  simp [extendResidueUnit]

@[simp] theorem finiteUnitsMap_extendResidueUnit_left (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 (hc.extendResidueUnit u) = u := by
  simp [extendResidueUnit_apply]

@[simp] theorem finiteUnitsMap_extendResidueUnit_right (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 (hc.extendResidueUnit u) = 1 := by
  simp [extendResidueUnit_apply]

/-- The two finite projections characterise extension by one. -/
theorem eq_extendResidueUnit_iff (w : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ)
    (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    w = hc.extendResidueUnit u ↔
      finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 w = u ∧
      finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 w = 1 := by
  rw [← hc.finiteUnitsMulEquiv.injective.eq_iff, extendResidueUnit_apply,
    MulEquiv.apply_symm_apply, finiteUnitsMulEquiv_apply, Prod.mk.injEq]

theorem extendResidueUnit_injective : Function.Injective hc.extendResidueUnit :=
  Function.LeftInverse.injective (finiteUnitsMap_extendResidueUnit_left hc)

@[simp] theorem extendResidueUnit_eq_one_iff (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    hc.extendResidueUnit u = 1 ↔ u = 1 := map_eq_one_iff _ hc.extendResidueUnit_injective

/-- The simultaneous congruences characterising a lift. -/
theorem mk_eq_extendResidueUnit_iff (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) (a : 𝓞 K) :
    Ideal.Quotient.mk (𝔮 * 𝔣).finitePart a = ↑(extendResidueUnit hc u) ↔
      Ideal.Quotient.mk 𝔮.finitePart a = u ∧ Ideal.Quotient.mk 𝔣.finitePart a = 1 := by
  have h : hc.finitePartMulEquiv ↑(extendResidueUnit hc u) = (u.val, 1) := by
    -- On underlying residues the unit equivalence is the ring equivalence on each factor.
    rw [extendResidueUnit_apply]
    exact congrArg (fun x ↦ (x.1.val, x.2.val)) (hc.finiteUnitsMulEquiv.apply_symm_apply (u, 1))
  rw [← hc.finitePartMulEquiv.injective.eq_iff, h, Prod.ext_iff]
  simp [finitePartMulEquiv]

/-- A nonzero simultaneous lift exists even for the trivial modulus. -/
theorem exists_ne_zero_mk_eq_and_mk_eq_one (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart)
    (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    ∃ a ≠ (0 : 𝓞 K), Ideal.Quotient.mk 𝔮.finitePart a = u ∧
      Ideal.Quotient.mk 𝔣.finitePart a = 1 := by
  exact hc.exists_ne_zero_mk_eq_and_mk_eq
    (by rw [← Modulus.mul_finitePart]; exact (𝔮 * 𝔣).finitePart_ne_bot) u.val 1

/-- Extension by one commutes with reduction of the varying factor. -/
@[simp] theorem finiteUnitsMap_extendResidueUnit (hr : IsCoprime 𝔯.finitePart 𝔣.finitePart)
    (h : (𝔮 * 𝔣).finitePart ∣ (𝔯 * 𝔣).finitePart) (u : (𝓞 K ⧸ 𝔯.finitePart)ˣ) :
    finiteUnitsMap h (extendResidueUnit hr u) =
      extendResidueUnit (hr.of_isCoprime_of_dvd_left
        (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h))
        (finiteUnitsMap (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h) u) := by
  have d := Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h
  rw [eq_extendResidueUnit_iff, finiteUnitsMap_finiteUnitsMap, finiteUnitsMap_finiteUnitsMap,
    ← finiteUnitsMap_finiteUnitsMap d
      (Modulus.dvd_iff.mp (𝔯.dvd_mul_right 𝔣)).1, finiteUnitsMap_extendResidueUnit_left,
    finiteUnitsMap_extendResidueUnit_right]
  exact ⟨rfl, rfl⟩

end IsCoprime
