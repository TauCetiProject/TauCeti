/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.Valuation.Discrete.HasExtension
public import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.Algebra.GroupWithZero.Range

/-!
# Discrete valuation extensions of nonarchimedean local fields

For a nonarchimedean local field `L`, `ValuativeRel.isRankOneDiscrete_valuation` makes
`ValuativeRel.valuation L` rank-one discrete. For any subfield `K` of `L`, this file relates the
value-group ramification index `(valuation L).ramificationIdx K` and the relative additive valuation
`(valuation L).realAddValOver K` to `ramificationIndex K L`, `IsTotallyRamified K L`, and
`normalizedValuation L`.

## Main results

* `TauCeti.ramificationIdx_valuation_eq_ramificationIndex`,
  `TauCeti.isTotallyRamified_iff_ramificationIdx_eq_finrank`, and
  `TauCeti.realAddValOver_valuation_coe_unit`: identification with `ramificationIndex K L` and
  `IsTotallyRamified K L` for any subfield `K` of a nonarchimedean local field `L`.
* `TauCeti.ramificationIndex_le_finrank`: `e(L/K) ≤ [L : K]` if `L` is finite over `K`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §§1, 4 and Chapter II, §1.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero

namespace TauCeti

section Extension

private def normalizedValuationUnitsEquiv : ℤᵐ⁰ˣ ≃* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.trans (MulEquiv.inv (Multiplicative ℤ))

private theorem normalizedValuationUnitsEquiv_unitsMap {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (x : Lˣ) :
    normalizedValuationUnitsEquiv
        (Units.map ((valuation L).discreteNormalization : L →* ℤᵐ⁰) x) =
      normalizedValuation L x := by
  apply WithZero.coe_inj.mp
  rw [← normalizedValuationWithZero_coe,
    normalizedValuationWithZero_eq_inv_discreteNormalization_valuation]
  simp [normalizedValuationUnitsEquiv]

variable {K L : Type*} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

/-- For any subfield `K` of a nonarchimedean local field `L`, the value-group ramification index
`(valuation L).ramificationIdx K` equals `ramificationIndex K L`. -/
@[simp]
theorem ramificationIdx_valuation_eq_ramificationIndex :
    (valuation L).ramificationIdx K = ramificationIndex K L := by
  have htop : (valuation L).discreteNormalization.valueGroup = ⊤ :=
    (valuation L).discreteNormalization.valueGroup_eq_top_of_surjective
      (valuation L).discreteNormalization_surjective
  have he_comp :
      (normalizedValuationUnitsEquiv : ℤᵐ⁰ˣ →* Multiplicative ℤ).comp
          (Units.map ((valuation L).discreteNormalization : L →* ℤᵐ⁰)) =
        normalizedValuation L :=
    MonoidHom.ext normalizedValuationUnitsEquiv_unitsMap
  have hcomap :
      ((valuation L).discreteNormalization.comap (algebraMap K L)).toMonoidWithZeroHom.toMonoidHom =
        ((valuation L).discreteNormalization : L →* ℤᵐ⁰).comp (algebraMap K L : K →* L) :=
    MonoidHom.ext fun x ↦ (valuation L).discreteNormalization.comap_apply (algebraMap K L) x
  have hmap : (((valuation L).discreteNormalization.comap (algebraMap K L)).valueGroup).map
        (normalizedValuationUnitsEquiv : ℤᵐ⁰ˣ →* Multiplicative ℤ) =
        ((normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))).range := by
    rw [MonoidWithZeroHom.valueGroup_eq_range_unitsMap, hcomap, Units.map_comp, MonoidHom.map_range,
      ← MonoidHom.comp_assoc, he_comp]
  rw [(valuation L).isEquiv_discreteNormalization.symm.ramificationIdx_eq,
    Valuation.ramificationIdx_def, htop, Subgroup.relIndex_top_right,
    ← Subgroup.index_map_equiv _ normalizedValuationUnitsEquiv, hmap, ramificationIndex_def]

/-- For a nonarchimedean local field `L` finite over a subfield `K`, the ramification index is at
most the degree: `e(L/K) ≤ [L : K]`. -/
theorem ramificationIndex_le_finrank [Module.Finite K L] :
    ramificationIndex K L ≤ Module.finrank K L := by
  rw [← ramificationIdx_valuation_eq_ramificationIndex]
  exact (valuation L).ramificationIdx_le_finrank

/-- `L / K` is totally ramified iff `(valuation L).ramificationIdx K = Module.finrank K L`. -/
theorem isTotallyRamified_iff_ramificationIdx_eq_finrank :
    IsTotallyRamified K L ↔ (valuation L).ramificationIdx K = Module.finrank K L := by
  rw [isTotallyRamified_iff_ramificationIndex_eq_finrank,
    ramificationIdx_valuation_eq_ramificationIndex]

/-- On `Lˣ`, `(valuation L).realAddValOver K` is `(normalizedValuation L x).toAdd / e(L/K)`. -/
@[simp]
theorem realAddValOver_valuation_coe_unit (x : Lˣ) :
    (valuation L).realAddValOver K (x : L) =
      ((((normalizedValuation L x).toAdd : ℝ) / (ramificationIndex K L : ℝ)) : WithTop ℝ) := by
  rw [(valuation L).realAddValOver_apply, intAddVal_valuation_coe_unit, WithTop.map_coe,
    ramificationIdx_valuation_eq_ramificationIndex]

end Extension

end TauCeti
