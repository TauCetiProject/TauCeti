/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The valuation subring of the p-adic valuation

The valuation subring of Mathlib's multiplicative p-adic valuation `Padic.mulValuation` is the
ring of p-adic integers.

## Main results

* `TauCeti.Padic.mulValuation_toSubring_eq_padicInt`: the underlying subring of the valuation
  subring of `Padic.mulValuation` is `PadicInt.subring p`.
* `TauCeti.Padic.mulValuationSubringEquiv`: the induced ring isomorphism with `ℤ_[p]`, which is
  the identity on underlying p-adic numbers (`TauCeti.Padic.coe_mulValuationSubringEquiv`).
-/

public section

namespace TauCeti.Padic

variable (p : ℕ) [Fact p.Prime]

/-- The valuation subring of the multiplicative p-adic valuation is the ring of p-adic integers. -/
theorem mulValuation_toSubring_eq_padicInt :
    (Padic.mulValuation (p := p)).valuationSubring.toSubring = PadicInt.subring p := by
  ext x
  rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff,
    PadicInt.mem_subring_iff]
  calc
    Padic.mulValuation x ≤ 1 ↔ ¬ Padic.mulValuation (1 : ℚ_[p]) < Padic.mulValuation x := by
      rw [map_one, not_lt]
    _ ↔ ¬ ‖(1 : ℚ_[p])‖ < ‖x‖ := (not_congr Padic.norm_lt_norm_iff_mulValuation_lt).symm
    _ ↔ ‖x‖ ≤ 1 := by rw [norm_one, not_lt]

/-- The valuation subring of the multiplicative p-adic valuation is isomorphic to `ℤ_[p]`,
by the identity on underlying p-adic numbers. -/
noncomputable def mulValuationSubringEquiv :
    (Padic.mulValuation (p := p)).valuationSubring ≃+* ℤ_[p] :=
  RingEquiv.subringCongr (mulValuation_toSubring_eq_padicInt p)

/-- The isomorphism `TauCeti.Padic.mulValuationSubringEquiv` is the identity on underlying
p-adic numbers. -/
@[simp]
theorem coe_mulValuationSubringEquiv (x : (Padic.mulValuation (p := p)).valuationSubring) :
    (mulValuationSubringEquiv p x : ℚ_[p]) = x := by
  rw [mulValuationSubringEquiv]
  exact RingEquiv.coe_subringCongr_apply _ x

end TauCeti.Padic
