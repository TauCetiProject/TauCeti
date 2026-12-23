/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Basic
import TauCeti.Algebra.Group.Units.Prod

/-!
# Residue units at a product of moduli

For moduli `𝔮` and `𝔣` with coprime finite parts, the Chinese remainder theorem identifies
a residue unit modulo `𝔮 * 𝔣` with its two reductions. Only the finite parts enter here.

## Main results

* `IsCoprime.finiteUnitsMulEquiv` gives the multiplicative equivalence.
* `IsCoprime.extendResidueUnit` embeds the units modulo the first factor by setting the second
  component to one. `IsCoprime.mk_eq_extendResidueUnit_iff` characterises the integral
  representatives of the image by two simultaneous congruences.
* `IsCoprime.finiteUnitsMap_extendResidueUnit` shows that extension by one commutes with
  reduction in the first factor. In particular this applies to the levels `(pⁿ) * 𝔣` when
  `p` is nonzero and `𝔣` has finite part coprime to `(p)`.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔮 𝔣 𝔯 : Modulus K}

namespace IsCoprime

/-- The Chinese remainder isomorphism on the finite parts of two moduli. -/
private def finitePartMulEquiv (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    𝓞 K ⧸ (𝔮 * 𝔣).finitePart ≃+* (𝓞 K ⧸ 𝔮.finitePart) × (𝓞 K ⧸ 𝔣.finitePart) :=
  (Ideal.quotEquivOfEq (Modulus.mul_finitePart 𝔮 𝔣)).trans
    (Ideal.quotientMulEquivQuotientProd _ _ hc)

/-- The Chinese remainder isomorphism on residue units. -/
def finiteUnitsMulEquiv (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ ≃* (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ :=
  (Units.mapEquiv hc.finitePartMulEquiv.toMulEquiv).trans MulEquiv.prodUnits

variable (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart)

/-- The two components of the Chinese remainder equivalence are the reduction maps. -/
theorem finiteUnitsMulEquiv_apply (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    finiteUnitsMulEquiv hc u =
      (finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 u,
       finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 u) := by
  rw [finiteUnitsMulEquiv, MulEquiv.trans_apply, ← MulEquiv.eq_symm_apply]
  apply Units.ext
  rw [Units.coe_mapEquiv, MulEquiv.val_prodUnits_symm_apply, Prod.ext_iff]
  simp [finitePartMulEquiv, Ideal.quotEquivOfEq_eq_factor]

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
  rw [← hc.fst_finiteUnitsMulEquiv, MulEquiv.apply_symm_apply]

@[simp] theorem finiteUnitsMap_finiteUnitsMulEquiv_symm_right
    (x : (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1
      ((finiteUnitsMulEquiv hc).symm x) = x.2 := by
  rw [← hc.snd_finiteUnitsMulEquiv, MulEquiv.apply_symm_apply]

/-- Extend a residue unit by one at the coprime factor. -/
def extendResidueUnit :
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

/-- Reduction at the first factor recovers the input, so extension by one is injective. -/
theorem extendResidueUnit_injective : Function.Injective hc.extendResidueUnit :=
  Function.LeftInverse.injective (finiteUnitsMap_extendResidueUnit_left hc)

@[simp] theorem extendResidueUnit_eq_one_iff (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    hc.extendResidueUnit u = 1 ↔ u = 1 := map_eq_one_iff _ hc.extendResidueUnit_injective

/-- An integer represents the extension of `u` exactly when it reduces to `u` at the first
factor and to one at the second. -/
theorem mk_eq_extendResidueUnit_iff (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) (a : 𝓞 K) :
    Ideal.Quotient.mk (𝔮 * 𝔣).finitePart a = ↑(extendResidueUnit hc u) ↔
      Ideal.Quotient.mk 𝔮.finitePart a = u ∧ Ideal.Quotient.mk 𝔣.finitePart a = 1 := by
  rw [extendResidueUnit_apply, finiteUnitsMulEquiv, MulEquiv.symm_trans_apply]
  simp only [Units.mapEquiv_symm, Units.coe_mapEquiv, MulEquiv.val_prodUnits_symm_apply,
    MulEquiv.eq_symm_apply]
  simp [Prod.ext_iff, finitePartMulEquiv]

/-- Extension by one commutes with reduction of the varying factor. -/
@[simp] theorem finiteUnitsMap_extendResidueUnit (hr : IsCoprime 𝔯.finitePart 𝔣.finitePart)
    (h : (𝔮 * 𝔣).finitePart ∣ (𝔯 * 𝔣).finitePart) (u : (𝓞 K ⧸ 𝔯.finitePart)ˣ) :
    finiteUnitsMap h (extendResidueUnit hr u) =
      extendResidueUnit (hr.of_isCoprime_of_dvd_left
        (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h))
        (finiteUnitsMap (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h) u) := by
  have d := Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h
  rw [eq_extendResidueUnit_iff]
  constructor
  · rw [finiteUnitsMap_finiteUnitsMap, ← finiteUnitsMap_finiteUnitsMap d
      (Modulus.dvd_iff.mp (𝔯.dvd_mul_right 𝔣)).1, finiteUnitsMap_extendResidueUnit_left]
  · rw [finiteUnitsMap_finiteUnitsMap, finiteUnitsMap_extendResidueUnit_right]

end IsCoprime
