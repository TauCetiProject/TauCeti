/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.WithTop.Untop0
public import TauCeti.NumberTheory.LocalField.NormedField
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.Valuation.Discrete.HasExtension
public import TauCeti.RingTheory.Valuation.ValuativeRel.ValueGroup
import TauCeti.Algebra.GroupWithZero.Range

/-!
# Discrete valuations of nonarchimedean local fields

For a nonarchimedean local field `K`, `ValuativeRel.isRankOneDiscrete_valuation` makes
`ValuativeRel.valuation K` rank-one discrete. This file relates its discrete normalization
`discreteNormalization` and normalized additive valuations `intAddVal`, `realAddVal`, and
`realAddValOver` to the local-field API (`normalizedValuation`, `normalizedValuationWithZero`,
`normalizedNormedField`, `ramificationIndex`, `IsTotallyRamified`).

## Main results

* `TauCeti.normalizedValuationWithZero_eq_inv_discreteNormalization_valuation`,
  `TauCeti.intAddVal_valuation_coe_unit`, and
  `TauCeti.normalizedNormedField_norm_eq_rpow_neg_realAddVal_valuation`: comparison with
  `normalizedValuationWithZero`, `normalizedValuation`, and `normalizedNormedField`.
* `TauCeti.ramificationIdx_valuation_eq_ramificationIndex`,
  `TauCeti.isTotallyRamified_iff_ramificationIdx_eq_finrank`, and
  `TauCeti.realAddValOver_valuation_coe_unit`: identification with `ramificationIndex K L` and
  `IsTotallyRamified K L` for any subfield `K` of a nonarchimedean local field `L`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §§1, 4 and Chapter II, §1.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField
open scoped WithZero NNRat

namespace TauCeti

section SingleField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- On a nonarchimedean local field `K`, `normalizedValuationWithZero K` is the pointwise inverse
of `(valuation K).discreteNormalization`. -/
theorem normalizedValuationWithZero_eq_inv_discreteNormalization_valuation (x : K) :
    normalizedValuationWithZero K x = ((valuation K).discreteNormalization x)⁻¹ :=
  (valuation K).discreteNormalization.normalizedValuationWithZero_eq_inv_of_surjective
    (valuation K).discreteNormalization_surjective x

/-- On `Kˣ`, `(valuation K).intAddVal` agrees with `(normalizedValuation K x).toAdd`. -/
@[simp]
theorem intAddVal_valuation_coe_unit (x : Kˣ) :
    (valuation K).intAddVal (x : K) = ((normalizedValuation K x).toAdd : WithTop ℤ) := by
  rw [(valuation K).intAddVal_of_ne_zero x.ne_zero, toAdd_normalizedValuation_eq_ord]

/-- In `normalizedNormedField K`, every nonzero element has norm
`(Nat.card 𝓀[K]) ^ (-((valuation K).realAddVal x).untop₀)`. -/
theorem normalizedNormedField_norm_eq_rpow_neg_realAddVal_valuation {x : K} (hx : x ≠ 0) :
    letI := normalizedNormedField K
    ‖x‖ = (Nat.card 𝓀[K] : ℝ) ^ (-((valuation K).realAddVal x).untop₀) := by
  let _ := normalizedNormedField K
  rw [normalizedNormedField_norm_def, normalizedAbsoluteValue_apply_ne_zero x hx,
    (valuation K).realAddVal_of_ne_zero hx, WithTop.untop₀_coe, NNRat.cast_zpow,
    NNRat.cast_natCast, ← Real.rpow_intCast, Int.cast_neg, toAdd_normalizedValuation_eq_ord,
    Units.val_mk0]

private def normalizedValuationUnitsEquiv : ℤᵐ⁰ˣ ≃* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.trans (MulEquiv.inv (Multiplicative ℤ))

private theorem normalizedValuationUnitsEquiv_unitsMap (x : Kˣ) :
    normalizedValuationUnitsEquiv
        (Units.map ((valuation K).discreteNormalization : K →* ℤᵐ⁰) x) =
      normalizedValuation K x := by
  apply WithZero.coe_inj.mp
  rw [← normalizedValuationWithZero_coe,
    normalizedValuationWithZero_eq_inv_discreteNormalization_valuation]
  simp [normalizedValuationUnitsEquiv]

end SingleField

section Extension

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
