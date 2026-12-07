/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# The valuation subring of the p-adic valuation

The valuation subring of Mathlib's multiplicative p-adic valuation `Padic.mulValuation` is the
ring of p-adic integers.

## Main results

* `TauCeti.Padic.mulValuation_valuationSubring_toSubring_eq_padicInt_subring`: the underlying
  subring of the valuation subring of `Padic.mulValuation` is `PadicInt.subring p`.
* `TauCeti.Padic.mulValuationSubringEquiv`: the induced ring isomorphism with `ℤ_[p]`, which is
  the identity on underlying p-adic numbers (`TauCeti.Padic.coe_mulValuationSubringEquiv_apply`
  and `TauCeti.Padic.coe_mulValuationSubringEquiv_symm_apply`).
-/

public section

namespace TauCeti.Padic

variable (p : ℕ) [Fact p.Prime]

/-- The valuation subring of the multiplicative p-adic valuation is the ring of p-adic integers. -/
theorem mulValuation_valuationSubring_toSubring_eq_padicInt_subring :
    (Padic.mulValuation (p := p)).valuationSubring.toSubring = PadicInt.subring p := by
  ext x
  rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff,
    PadicInt.mem_subring_iff, mulValuation_le_one_iff]

/-- The valuation subring of the multiplicative p-adic valuation is isomorphic to `ℤ_[p]`,
by the identity on underlying p-adic numbers. -/
noncomputable def mulValuationSubringEquiv :
    (Padic.mulValuation (p := p)).valuationSubring ≃+* ℤ_[p] :=
  RingEquiv.subringCongr (mulValuation_valuationSubring_toSubring_eq_padicInt_subring p)

/-- The isomorphism `TauCeti.Padic.mulValuationSubringEquiv` is the identity on underlying
p-adic numbers. -/
@[simp]
theorem coe_mulValuationSubringEquiv_apply
    (x : (Padic.mulValuation (p := p)).valuationSubring) :
    (mulValuationSubringEquiv p x : ℚ_[p]) = x :=
  RingEquiv.coe_subringCongr_apply _ x

/-- The inverse of `TauCeti.Padic.mulValuationSubringEquiv` is the identity on underlying
p-adic numbers. -/
@[simp]
theorem coe_mulValuationSubringEquiv_symm_apply (y : ℤ_[p]) :
    ((mulValuationSubringEquiv p).symm y : ℚ_[p]) = y :=
  RingEquiv.coe_subringCongr_apply
    (mulValuation_valuationSubring_toSubring_eq_padicInt_subring p).symm y

end TauCeti.Padic
