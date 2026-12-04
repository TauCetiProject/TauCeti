/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Prime.Defs

/-!
# Divisibility by a prime is unchanged by a power factor prime to it

If a prime `p` does not divide `u`, then multiplying `a` by any power of `u` does not change
whether `p` divides it. For example, replacing an integer radicand `a` by `a * u ^ 2` with
`p ∤ u` keeps it in the same square class without changing whether `p` divides it.

Dually, if `p` is a left nonzerodivisor and does not divide `a`, then multiplying `b` by a power
of `p` does not change whether `a` divides it.

## Main results

* `Prime.dvd_mul_pow_iff`: for a prime `p` with `p ∤ u`, `p ∣ a * u ^ n ↔ p ∣ a`.
* `Prime.dvd_of_dvd_pow_mul_of_not_dvd`: dually, for a prime left nonzerodivisor `p` with
  `p ∤ a`, `a ∣ p ^ n * b` implies `a ∣ b`.
-/

public section

variable {M : Type*} [CommMonoidWithZero M] {p a u : M}

/-- If a prime `p` does not divide `u`, then `p` divides `a * u ^ n` exactly when it
divides `a`. -/
@[simp]
theorem Prime.dvd_mul_pow_iff (hp : Prime p) (hu : ¬ p ∣ u) {n : ℕ} :
    p ∣ a * u ^ n ↔ p ∣ a := by
  rw [hp.dvd_mul, or_iff_left (mt hp.dvd_of_dvd_pow hu)]

/-- If a prime `p` is a left nonzerodivisor and does not divide `a`, then `a ∣ p ^ n * b`
implies `a ∣ b`. -/
theorem Prime.dvd_of_dvd_pow_mul_of_not_dvd (hp : Prime p) (hreg : IsLeftRegular p)
    (ha : ¬ p ∣ a) {b : M} : ∀ {n : ℕ}, a ∣ p ^ n * b → a ∣ b
  | 0, h => by simpa using h
  | n + 1, ⟨y, hy⟩ => by
    rw [pow_succ', mul_assoc] at hy
    obtain ⟨w, rfl⟩ := (hp.dvd_mul.mp (hy ▸ dvd_mul_right p _)).resolve_left ha
    exact hp.dvd_of_dvd_pow_mul_of_not_dvd hreg ha (n := n)
      ⟨w, hreg (show p * (p ^ n * b) = p * (a * w) by rw [hy, mul_left_comm])⟩
