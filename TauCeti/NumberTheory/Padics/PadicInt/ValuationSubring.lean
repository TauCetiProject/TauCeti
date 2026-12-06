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

* `TauCeti.Padic.mulValuation_le_one_iff`: a p-adic number has multiplicative valuation at most
  one exactly when its norm is at most one.
* `TauCeti.Padic.mulValuation_toSubring_eq_padicInt`: the underlying subring of the valuation
  subring of `Padic.mulValuation` is `PadicInt.subring p`.
* `TauCeti.Padic.mulValuationSubringEquiv`: the induced ring isomorphism with `ℤ_[p]`, which is
  the identity on underlying p-adic numbers (`TauCeti.Padic.coe_mulValuationSubringEquiv`).
-/

public section

namespace TauCeti.Padic

variable (p : ℕ) [Fact p.Prime]

variable {p} in
/-- A p-adic number has multiplicative p-adic valuation at most one exactly when its norm is at
most one. -/
theorem mulValuation_le_one_iff {x : ℚ_[p]} : Padic.mulValuation x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa only [norm_one, map_one] using
    (le_iff_le_iff_lt_iff_lt.2 (Padic.norm_lt_norm_iff_mulValuation_lt (x := 1) (y := x))).symm

/-- The valuation subring of the multiplicative p-adic valuation is the ring of p-adic integers. -/
theorem mulValuation_toSubring_eq_padicInt :
    (Padic.mulValuation (p := p)).valuationSubring.toSubring = PadicInt.subring p := by
  ext x
  rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff,
    PadicInt.mem_subring_iff, mulValuation_le_one_iff]

/-- The valuation subring of the multiplicative p-adic valuation is isomorphic to `ℤ_[p]`,
by the identity on underlying p-adic numbers. -/
noncomputable def mulValuationSubringEquiv :
    (Padic.mulValuation (p := p)).valuationSubring ≃+* ℤ_[p] where
  toFun x := Padic.lift x <| mulValuation_le_one_iff.1 <|
    (Valuation.mem_valuationSubring_iff _ _).1 x.property
  invFun y := ⟨y, (Valuation.mem_valuationSubring_iff _ _).2 <|
    mulValuation_le_one_iff.2 <| PadicInt.norm_def.symm.trans_le y.norm_le_one⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := PadicInt.ext (by simp)
  map_mul' x y := PadicInt.ext (by simp)
  map_add' x y := PadicInt.ext (by simp)

/-- The isomorphism `TauCeti.Padic.mulValuationSubringEquiv` is the identity on underlying
p-adic numbers. -/
@[simp]
theorem coe_mulValuationSubringEquiv (x : (Padic.mulValuation (p := p)).valuationSubring) :
    (mulValuationSubringEquiv p x : ℚ_[p]) = x := by
  simp [mulValuationSubringEquiv]

end TauCeti.Padic
