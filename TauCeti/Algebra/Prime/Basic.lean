/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Regular.Basic

/-!
# Divisibility by a prime is unchanged by a power factor prime to it

If a prime `p` does not divide `u`, then multiplying `a` by any power of `u` does not change
whether `p` divides it. For example, replacing an integer radicand `a` by `a * u ^ 2` with
`p ∤ u` keeps it in the same square class without changing whether `p` divides it.

Dually, if `p` is a left nonzerodivisor and does not divide `a`, then multiplying `b` by a power
of `p` does not change whether `a` divides it, and `p ^ n ∣ a * b` implies `p ^ n ∣ b`.

## Main results

* `Prime.dvd_mul_pow_iff`: for a prime `p` with `p ∤ u`, `p ∣ a * u ^ n ↔ p ∣ a`.
* `Prime.pow_dvd_pow_mul_iff_of_not_dvd`: if `p ∤ x`, then `p ^ m ∣ x ^ n * y ↔ p ^ m ∣ y`.
* `Prime.dvd_of_dvd_pow_mul_of_not_dvd`: dually, for a prime left nonzerodivisor `p` with
  `p ∤ a`, `a ∣ p ^ n * b` implies `a ∣ b`.
* `Prime.pow_dvd_of_dvd_mul_left_of_isLeftRegular`: for a prime left nonzerodivisor `p` with
  `p ∤ a`, `p ^ n ∣ a * b` implies `p ^ n ∣ b`.
-/

public section

variable {M : Type*} [CommMonoidWithZero M] {p a u : M}

/-- If a prime `p` does not divide `u`, then `p` divides `a * u ^ n` exactly when it
divides `a`. -/
@[simp]
theorem Prime.dvd_mul_pow_iff (hp : Prime p) (hu : ¬ p ∣ u) {n : ℕ} :
    p ∣ a * u ^ n ↔ p ∣ a := by
  rw [hp.dvd_mul, or_iff_left (mt hp.dvd_of_dvd_pow hu)]

/-- A power of a factor not divisible by a prime does not affect prime-power divisibility. -/
theorem Prime.pow_dvd_pow_mul_iff_of_not_dvd [IsCancelMulZero M]
    {x : M} (hp : Prime p) (hx : ¬ p ∣ x)
    (m n : ℕ) {y : M} : p ^ m ∣ x ^ n * y ↔ p ^ m ∣ y :=
  ⟨hp.pow_dvd_of_dvd_mul_left m (mt hp.dvd_of_dvd_pow hx), fun h ↦ h.mul_left _⟩

/-- If a prime `p` is a left nonzerodivisor and does not divide `a`, then `a ∣ p ^ n * b`
implies `a ∣ b`. -/
theorem Prime.dvd_of_dvd_pow_mul_of_not_dvd (hp : Prime p) (hreg : IsLeftRegular p)
    (ha : ¬ p ∣ a) {b : M} : ∀ {n : ℕ}, a ∣ p ^ n * b → a ∣ b
  | 0, h => by simpa using h
  | n + 1, ⟨y, hy⟩ => by
    rw [pow_succ', mul_assoc] at hy
    obtain ⟨w, rfl⟩ := (hp.dvd_mul.mp (hy ▸ dvd_mul_right p _)).resolve_left ha
    refine hp.dvd_of_dvd_pow_mul_of_not_dvd hreg ha (n := n) (hreg.dvd_cancel_left.mp ⟨w, ?_⟩)
    rw [hy, mul_left_comm, ← mul_assoc]

/-- A left-regular prime `p` not dividing `a` cancels `a` from `p ^ n ∣ a * b`. This is
`Prime.pow_dvd_of_dvd_mul_left` with left-regularity of `p` in place of global cancellation. -/
theorem Prime.pow_dvd_of_dvd_mul_left_of_isLeftRegular {b : M} (hp : Prime p)
    (hreg : IsLeftRegular p) (n : ℕ) (h : ¬ p ∣ a) (h' : p ^ n ∣ a * b) : p ^ n ∣ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, rfl⟩ := ih (dvd_trans (pow_dvd_pow p n.le_succ) h')
    rw [pow_succ]
    refine mul_dvd_mul_left _ ((hp.dvd_or_dvd ?_).resolve_left h)
    rwa [← (hreg.pow n).dvd_cancel_left, ← pow_succ, mul_left_comm]
