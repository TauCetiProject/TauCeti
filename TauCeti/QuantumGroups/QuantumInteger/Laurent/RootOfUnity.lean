/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
import TauCeti.Algebra.Ring.Units

/-!
# Values of Laurent quantum integers and roots of unity

Let `[n]_u` be the value at a unit `u` of a ring of the Laurent polynomial `[n]_v`
(`TauCeti.laurentQuantumInteger`), for an integer `n`. This file proves, when the ring has no zero
divisors and `u² ≠ 1`, that `[n]_u` vanishes exactly when `(u²)ⁿ = 1`, and that
`[n + m]_u = u^m [n]_u` when `(u²)^m = 1`. The ring need not be commutative.

For natural numbers `n`, the vanishing criterion at the loop parameter `δ = u + u⁻¹` is
`TauCeti.qInt_add_inv_eq_zero_iff`.

## Main results

* `TauCeti.laurentEval_laurentQuantumInteger_eq_zero_iff`: `[n]_u = 0 ↔ (u²)ⁿ = 1`.
* `TauCeti.laurentEval_laurentQuantumInteger_add_of_sq_zpow_eq_one`: `[n + m]_u = u^m [n]_u` when
  `(u²)^m = 1`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {A : Type*} [Ring A] [NoZeroDivisors A]

/-- `[n]_u = 0` exactly when `uⁿ = u⁻ⁿ`, if `u² ≠ 1` in a ring without zero divisors. -/
private theorem laurentEval_laurentQuantumInteger_eq_zero_iff_zpow_eq {u : Aˣ} (hu : u ^ 2 ≠ 1)
    (n : ℤ) : laurentEval (R := ℤ) u (laurentQuantumInteger n) = 0 ↔ u ^ n = u ^ (-n) := by
  have h : (u : A) - (u⁻¹ : Aˣ) ≠ 0 := Units.val_sub_val_inv_ne_zero
    (by rintro rfl; exact hu (one_pow 2)) (by rintro rfl; exact hu neg_one_sq)
  rw [← mul_eq_zero_iff_left h, sub_inv_mul_laurentEval_laurentQuantumInteger, sub_eq_zero,
    Units.val_inj]

/-- **The zeros of the quantum integers**: in a ring without zero divisors, if `u² ≠ 1`, then
`[n]_u = 0` exactly when `(u²)ⁿ = 1`. If `u² = 1`, then `[n]_u = ±n`. -/
theorem laurentEval_laurentQuantumInteger_eq_zero_iff {u : Aˣ} (hu : u ^ 2 ≠ 1) (n : ℤ) :
    laurentEval (R := ℤ) u (laurentQuantumInteger n) = 0 ↔ (u ^ 2) ^ n = 1 := by
  rw [laurentEval_laurentQuantumInteger_eq_zero_iff_zpow_eq hu, zpow_neg, eq_inv_iff_mul_eq_one,
    ← pow_two, ← zpow_natCast (u ^ n), zpow_comm, zpow_natCast]

/-- **The quantum integers are periodic up to sign**: in a ring without zero divisors, if `u² ≠ 1`
and `(u²)^m = 1`, then `[n + m]_u = u^m [n]_u`, where `u^m = ±1`. -/
theorem laurentEval_laurentQuantumInteger_add_of_sq_zpow_eq_one {u : Aˣ} (hu : u ^ 2 ≠ 1) (n : ℤ)
    {m : ℤ} (hm : (u ^ 2) ^ m = 1) :
    laurentEval (R := ℤ) u (laurentQuantumInteger (n + m)) =
      ((u ^ m : Aˣ) : A) * laurentEval (R := ℤ) u (laurentQuantumInteger n) := by
  have h0 := (laurentEval_laurentQuantumInteger_eq_zero_iff hu m).mpr hm
  have hinv := (laurentEval_laurentQuantumInteger_eq_zero_iff_zpow_eq hu m).mp h0
  rw [laurentQuantumInteger_add, map_add, map_mul, map_mul, laurentEval_T, laurentEval_T, h0,
    mul_zero, zero_add, ← hinv]

end TauCeti
