/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Int.Order.Basic

/-!
# Denominators of quadratic exponents

`HabiroNahmSeries.HasQuadraticDenominator` says that a positive integer clears the
denominators of a rational exponent on integer tuples.
`HabiroNahmSeries.HasQuadraticDenominator.mul` uses closure of integer casts under
multiplication to show that positive multiples still clear the denominators.
-/

public section

namespace HabiroNahmSeries

/-- A positive integer `d` is a denominator for `Q` if `d * Q x` is integral for
every integer tuple `x`. This condition uses only the values of `Q`; it does not
require a particular representation of the quadratic exponent. See Garoufalidis–Zagier,
`Asymptotics of Nahm sums at roots of unity`, §3, before (16). -/
structure HasQuadraticDenominator {ι : Type*} (Q : (ι → ℤ) → ℚ) (d : ℤ) : Prop where
  /-- The denominator `d` is positive. -/
  pos : 0 < d
  /-- For each `x`, the scaled exponent `d * Q x` is the cast of an integer. -/
  exists_intCast_eq_mul (x : ι → ℤ) : ∃ z : ℤ, (z : ℚ) = (d : ℚ) * Q x

/-- If `d` clears the denominators of `Q` and `k` is positive, then `d * k`
also clears the denominators of `Q`. -/
theorem HasQuadraticDenominator.mul {ι : Type*} {Q : (ι → ℤ) → ℚ} {d k : ℤ}
    (hd : HasQuadraticDenominator Q d) (hk : 0 < k) : HasQuadraticDenominator Q (d * k) := by
  have hdk_pos : 0 < d * k := Int.mul_pos_iff.mpr (Or.inl ⟨hd.pos, hk⟩)
  refine ⟨hdk_pos, fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := hd.exists_intCast_eq_mul x
  refine ⟨z * k, ?_⟩
  calc
    ((z * k : ℤ) : ℚ) = ((d : ℚ) * Q x) * (k : ℚ) := by rw [Int.cast_mul, hz]
    _ = ((d * k : ℤ) : ℚ) * Q x := by rw [Int.cast_mul, mul_right_comm]

end HabiroNahmSeries
