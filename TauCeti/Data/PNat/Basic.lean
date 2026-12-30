/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic

/-!
# Exact division and truncation of positive integers

For positive integers `k ∣ m`, `PNat.divExact m k` is the quotient `m / k` as a positive integer.
This file identifies it with the natural-number quotient. It also computes the truncation
`Nat.toPNat'` at `1`, and shows that `Nat.toPNat`, which turns a natural number with a proof of its
positivity into a positive integer, is inverse to the coercion.

## Main results

* `PNat.coe_divExact`: for `k ∣ m`, `(PNat.divExact m k : ℕ) = m / k`.
* `Nat.toPNat'_one`: `Nat.toPNat' 1 = 1`.
* `Nat.toPNat_one`: `Nat.toPNat 1 h = 1`.
* `Nat.toPNat_mul_toPNat_div`: `d * (m / d) = m` as positive integers, for `d ∣ m`.
* `Nat.toPNat_coe`, `PNat.coe_toPNat`: `Nat.toPNat` is inverse to the coercion `ℕ+ → ℕ`.
-/

public section

namespace PNat

/-- For `k ∣ m`, the exact quotient `PNat.divExact m k` is the natural-number quotient `m / k`. -/
theorem coe_divExact {m k : ℕ+} (h : k ∣ m) : (divExact m k : ℕ) = m / k :=
  (Nat.div_eq_of_eq_mul_right k.pos (by rw [← mul_coe, mul_div_exact h])).symm

/-- The coercion of a positive integer to `ℕ`, turned back into a positive integer. -/
@[simp]
theorem coe_toPNat (n : ℕ+) (h : 0 < (n : ℕ)) : (n : ℕ).toPNat h = n :=
  rfl

end PNat

/-- The value of `n.toPNat h` is `n`. -/
@[simp]
theorem Nat.toPNat_coe (n : ℕ) (h : 0 < n) : (n.toPNat h : ℕ) = n :=
  rfl

/-- The natural number `1`, with a proof of its positivity, is the positive integer `1`. -/
@[simp]
theorem Nat.toPNat_one (h : 0 < 1) : Nat.toPNat 1 h = 1 :=
  PNat.eq (Nat.toPNat_coe 1 h)

/-- For `d ∣ m`, the product of `d` and `m / d` as positive integers is `m`. -/
theorem Nat.toPNat_mul_toPNat_div {d m : ℕ} (h : d ∣ m) (hd : 0 < d) (hmd : 0 < m / d)
    (hm : 0 < m) : d.toPNat hd * (m / d).toPNat hmd = m.toPNat hm :=
  PNat.eq (by simp [Nat.mul_div_cancel' h])

/-- The natural number `1`, as a positive integer, is `1`. -/
@[simp]
theorem Nat.toPNat'_one : Nat.toPNat' 1 = 1 :=
  PNat.eq (by simp)
