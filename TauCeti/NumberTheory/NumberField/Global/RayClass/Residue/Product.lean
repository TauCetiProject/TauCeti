/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Basic
import TauCeti.Algebra.Group.Units.Prod
import TauCeti.RingTheory.Ideal.Quotient.Units

/-!
# Residue units at a product of moduli

For moduli `𝔮` and `𝔣` with coprime finite parts, the Chinese remainder theorem identifies
a residue unit modulo `𝔮 * 𝔣` with its two reductions. Only the finite parts enter here. The
equivalence and the extension by one are `Ideal.unitsQuotientMulEquivProd` and `Ideal.extendUnit`
for the finite parts of the moduli.

## Main results

* `IsCoprime.finiteUnitsMulEquiv` gives the multiplicative equivalence.
* `IsCoprime.extendResidueUnit` embeds the units modulo the first factor by setting the second
  component to one. `IsCoprime.mk_eq_extendResidueUnit_iff` characterises the integral
  representatives of the image by two simultaneous congruences.
* `IsCoprime.finiteUnitsMap_extendResidueUnit` shows that extension by one commutes with
  reduction in the first factor. In particular this applies to the levels `(pⁿ) * 𝔣` when
  `p` is nonzero and `𝔣` has finite part coprime to `(p)`.
* `TauCeti.GlobalNumberFields.exists_finiteUnitsMap_eq_one_and_map_factor_eq` lifts a unit modulo an
  ideal `I` to a residue unit of a modulus with finite part `I * 𝔮.finitePart` that is trivial
  modulo `𝔮.finitePart`, when the two factors are coprime.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔮 𝔣 𝔯 : Modulus K}

namespace TauCeti.GlobalNumberFields

/-- `finiteUnitsMap` is the map on units induced by the reduction between the quotients. -/
private theorem finiteUnitsMap_eq_units_map (h : 𝔮.finitePart ∣ 𝔯.finitePart)
    (a : (𝓞 K ⧸ 𝔯.finitePart)ˣ) :
    finiteUnitsMap h a = Units.map (Ideal.Quotient.factor (Ideal.le_of_dvd h) :
      𝓞 K ⧸ 𝔯.finitePart →* 𝓞 K ⧸ 𝔮.finitePart) a :=
  Units.ext (coe_finiteUnitsMap h a)

/-- **The Chinese remainder theorem for the kernel of reduction of residue units.** If the finite
part of `𝔯` is the product of `I` and the finite part of `𝔮`, the two being coprime, every unit
modulo `I` is the reduction of a residue unit of `𝔯` that reduces to one modulo `𝔮.finitePart`. -/
theorem exists_finiteUnitsMap_eq_one_and_map_factor_eq {I : Ideal (𝓞 K)}
    (hfin : 𝔯.finitePart = I * 𝔮.finitePart) (hcop : IsCoprime I 𝔮.finitePart) (u : (𝓞 K ⧸ I)ˣ) :
    ∃ a : (𝓞 K ⧸ 𝔯.finitePart)ˣ, finiteUnitsMap (Dvd.intro_left I hfin.symm) a = 1 ∧
      Units.map (Ideal.Quotient.factor (hfin.trans_le Ideal.mul_le_left)).toMonoidHom a = u :=
  ⟨Ideal.extendUnit hfin hcop u, (finiteUnitsMap_eq_units_map _ _).trans
    (Ideal.units_map_factor_extendUnit_right hfin hcop u),
    Ideal.units_map_factor_extendUnit_left hfin hcop u⟩

end TauCeti.GlobalNumberFields

namespace IsCoprime

/-- The Chinese remainder isomorphism on residue units: `Ideal.unitsQuotientMulEquivProd` for the
finite parts of the two moduli. -/
def finiteUnitsMulEquiv (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart) :
    (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ ≃* (𝓞 K ⧸ 𝔮.finitePart)ˣ × (𝓞 K ⧸ 𝔣.finitePart)ˣ :=
  Ideal.unitsQuotientMulEquivProd (Modulus.mul_finitePart 𝔮 𝔣) hc

variable (hc : IsCoprime 𝔮.finitePart 𝔣.finitePart)

/-- The two components of the Chinese remainder equivalence are the reduction maps. -/
theorem finiteUnitsMulEquiv_apply (u : (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ) :
    finiteUnitsMulEquiv hc u =
      (finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 u,
       finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 u) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> simp [finiteUnitsMulEquiv]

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

/-- Extend a residue unit by one at the coprime factor: `Ideal.extendUnit` for the finite parts of
the two moduli. -/
def extendResidueUnit :
    (𝓞 K ⧸ 𝔮.finitePart)ˣ →* (𝓞 K ⧸ (𝔮 * 𝔣).finitePart)ˣ :=
  Ideal.extendUnit (Modulus.mul_finitePart 𝔮 𝔣) hc

@[simp] theorem finiteUnitsMap_extendResidueUnit_left (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔮.dvd_mul_right 𝔣)).1 (hc.extendResidueUnit u) = u :=
  (finiteUnitsMap_eq_units_map _ _).trans (Ideal.units_map_factor_extendUnit_left _ hc u)

@[simp] theorem finiteUnitsMap_extendResidueUnit_right (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    finiteUnitsMap (Modulus.dvd_iff.mp (𝔣.dvd_mul_left 𝔮)).1 (hc.extendResidueUnit u) = 1 :=
  (finiteUnitsMap_eq_units_map _ _).trans (Ideal.units_map_factor_extendUnit_right _ hc u)

theorem extendResidueUnit_apply (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) :
    extendResidueUnit hc u = (finiteUnitsMulEquiv hc).symm (u, 1) := by
  rw [MulEquiv.eq_symm_apply, finiteUnitsMulEquiv_apply, finiteUnitsMap_extendResidueUnit_left,
    finiteUnitsMap_extendResidueUnit_right]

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

/-- An integer represents the extension of `u` exactly when it reduces to `u` at the first
factor and to one at the second. -/
theorem mk_eq_extendResidueUnit_iff (u : (𝓞 K ⧸ 𝔮.finitePart)ˣ) (a : 𝓞 K) :
    Ideal.Quotient.mk (𝔮 * 𝔣).finitePart a = ↑(extendResidueUnit hc u) ↔
      Ideal.Quotient.mk 𝔮.finitePart a = u ∧ Ideal.Quotient.mk 𝔣.finitePart a = 1 :=
  Ideal.mk_eq_extendUnit_iff _ hc u a

/-- Extension by one commutes with reduction of the varying factor. -/
@[simp] theorem finiteUnitsMap_extendResidueUnit (hr : IsCoprime 𝔯.finitePart 𝔣.finitePart)
    (h : (𝔮 * 𝔣).finitePart ∣ (𝔯 * 𝔣).finitePart) (u : (𝓞 K ⧸ 𝔯.finitePart)ˣ) :
    finiteUnitsMap h (extendResidueUnit hr u) =
      extendResidueUnit (hr.of_isCoprime_of_dvd_left
        (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h))
        (finiteUnitsMap (Modulus.finitePart_dvd_of_finitePart_mul_dvd_mul_right h) u) := by
  simp only [finiteUnitsMap_eq_units_map]
  exact Ideal.units_map_factor_extendUnit _ hr _ _ (Ideal.le_of_dvd h) _ le_rfl u

end IsCoprime
