/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.LogGauge

/-!
# Discrete valuations on `ℚ_[p]`

This file identifies the generic rank-one discrete valuation API attached to
`ValuativeRel.valuation ℚ_[p]` (`discreteNormalization`, `intAddVal`, `realAddVal`) with
Mathlib's `Padic.mulValuation` and `Padic.addValuation` and Tau Ceti's `TauCeti.padicRealValuation`.

## Main results

* `Padic.discreteNormalization_valuation`: `(ValuativeRel.valuation ℚ_[p]).discreteNormalization =
  Padic.mulValuation`.
* `Padic.intAddVal_valuation`: `(ValuativeRel.valuation ℚ_[p]).intAddVal = Padic.addValuation`.
* `Padic.realAddVal_valuation`:
  `(ValuativeRel.valuation ℚ_[p]).realAddVal = TauCeti.padicRealValuation p`.
-/

public section
noncomputable section

namespace Padic

variable (p : ℕ) [Fact p.Prime]

/-- On `ℚ_[p]`, `(ValuativeRel.valuation ℚ_[p]).discreteNormalization` equals
`Padic.mulValuation`. -/
@[simp]
theorem discreteNormalization_valuation :
    (ValuativeRel.valuation ℚ_[p]).discreteNormalization = Padic.mulValuation := by
  ext x
  exact inv_injective <|
    (TauCeti.normalizedValuationWithZero_eq_inv_discreteNormalization_valuation x).symm.trans
      (Padic.normalizedValuationWithZero_eq_inv_mulValuation p x)

/-- On `ℚ_[p]`, `(ValuativeRel.valuation ℚ_[p]).intAddVal` equals `Padic.addValuation`. -/
@[simp]
theorem intAddVal_valuation :
    (ValuativeRel.valuation ℚ_[p]).intAddVal = Padic.addValuation := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simpa [Padic.addValuation.apply hx] using
      (TauCeti.intAddVal_valuation_coe_unit (Units.mk0 x hx)).trans
        (congrArg ((↑) : ℤ → WithTop ℤ) (Padic.toAdd_normalizedValuation_eq_valuation p _))

/-- On `ℚ_[p]`, `(ValuativeRel.valuation ℚ_[p]).realAddVal` equals `TauCeti.padicRealValuation p`.
-/
@[simp]
theorem realAddVal_valuation :
    (ValuativeRel.valuation ℚ_[p]).realAddVal = TauCeti.padicRealValuation p := by
  ext x
  rw [Valuation.realAddVal_eq_map, Padic.intAddVal_valuation p, TauCeti.padicRealValuation_eq_map]

end Padic
