/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Units.Basic

/-!
# Products of differences of powers of a unit

Let `u` be a unit of a commutative ring such that every `u ^ b - 1` with `0 < b < t` divides
`d`. Then each difference `u ^ a - u ^ k` with `a ≠ k` below `t` divides `d`, so the product of
the `u ^ a - u ^ k` over the `k < t` other than a given `a < t` divides `d ^ (t - 1)`
(`Units.prod_pow_sub_pow_dvd_pow`).

Such products occur when a prime is chosen so that its Frobenius separates `t` given classes:
the product measures the loss in that choice, and the lemma bounds it by a fixed power of `d`
(a power of `ℓ` in the application to prime triangles, `TauCeti.GaloisRep.IsPrimeTriangle`).

## References

This follows `New.Selmer.mul_prod_pow_sub_pow_dvd` in
`src/New/Congruences/FirstOrder/TrianglePrimes.lean`, folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), stated there for `ℤ_ℓ` and `d` a power of `ℓ`.
-/

public section

open Finset

/-- Let `u` be a unit of a commutative ring such that every `u ^ b - 1` with `0 < b < t` divides
`d`. Then for `a < t` the product of the `u ^ a - u ^ k` over the `k < t` other than `a` divides
`d ^ (t - 1)`. -/
theorem Units.prod_pow_sub_pow_dvd_pow {R : Type*} [CommRing R] {d : R} {t a : ℕ} (u : Rˣ)
    (hu : ∀ b, 0 < b → b < t → (u : R) ^ b - 1 ∣ d) (ha : a < t) :
    ∏ k ∈ (range t).erase a, ((u : R) ^ a - (u : R) ^ k) ∣ d ^ (t - 1) := by
  have h_lt (b k : ℕ) (hkb : k < b) (hb : b < t) : (u : R) ^ b - (u : R) ^ k ∣ d := by
    rw [← Nat.sub_add_cancel hkb.le, pow_add, ← sub_one_mul, ← Units.val_pow_eq_pow_val u k,
      Units.mul_right_dvd]
    exact hu _ (Nat.sub_pos_of_lt hkb) (by omega)
  calc
    ∏ k ∈ (range t).erase a, ((u : R) ^ a - (u : R) ^ k) ∣ ∏ _k ∈ (range t).erase a, d :=
      prod_dvd_prod_of_dvd _ _ fun k hk ↦ by
        obtain ⟨hka, hk⟩ := mem_erase.1 hk
        rcases hka.lt_or_gt with hlt | hgt
        · exact h_lt a k hlt ha
        · simpa using (h_lt k a hgt (mem_range.1 hk)).neg_left
    _ = d ^ (t - 1) := by rw [prod_const, card_erase_of_mem (mem_range.2 ha), card_range]
