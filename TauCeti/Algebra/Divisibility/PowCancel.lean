/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Regular.Basic

import Mathlib.Algebra.Divisibility.Hom

/-!
# Cancelling powers in divisibility relations

Elementary monoid-level divisibility lemmas for cancelling a power factor `q ^ k`, iterating
single-factor divisibility descent along a monoid homomorphism to powers `y ^ m`, and establishing
uniqueness of the decomposition `p ^ m * a` with `¬ p ∣ a` for a left-regular element `p`.

## Main results

* `TauCeti.dvd_of_dvd_pow_mul`: if `y ∣ q * x → y ∣ x` for all `x`, then `y ∣ q ^ k * a` implies
  `y ∣ a`.
* `MonoidHom.pow_dvd_of_map_dvd_pow_mul`: if `φ y` is left-regular and
  `φ y ∣ φ (E ^ k * a) → y ∣ a` for all `k` and `a`, then `φ (y ^ m) ∣ φ (E ^ k * a)` implies
  `y ^ m ∣ a`.
* `TauCeti.eq_and_eq_of_pow_mul_eq_pow_mul`: if `p` is left-regular and divides neither `a` nor
  `b`, then `p ^ m * a = p ^ n * b` forces `m = n` and `a = b`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` (`New.Period.dvd_of_dvd_prime_pow_mul`) and
`src/Lib/PadicHodge/RadiusLemma.lean` (`New.Lift.Chart.tau_pow_dvd_of_dvd_E_pow_mul`).
-/

public section

/-- Cancels a power `q ^ k` from `y ∣ q ^ k * a` whenever `y ∣ q * x` implies `y ∣ x`. -/
theorem TauCeti.dvd_of_dvd_pow_mul {R : Type*} [Monoid R] {q y a : R} {k : ℕ}
    (hreg : ∀ x, y ∣ q * x → y ∣ x) (h : y ∣ q ^ k * a) : y ∣ a := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc] at h; exact ih (hreg _ h)

/-- Iterates a single-factor divisibility descent `φ y ∣ φ (E ^ k * a) → y ∣ a` to powers `y ^ m`
when `φ y` is left-regular. -/
theorem MonoidHom.pow_dvd_of_map_dvd_pow_mul {R B : Type*} [CommMonoid R] [Monoid B]
    (φ : R →* B) {y E : R} (hy : IsLeftRegular (φ y))
    (hstep : ∀ {k : ℕ} {a : R}, φ y ∣ φ (E ^ k * a) → y ∣ a)
    {m k : ℕ} {a : R} (hdvd : φ (y ^ m) ∣ φ (E ^ k * a)) : y ^ m ∣ a := by
  induction m generalizing a with
  | zero => exact pow_zero y ▸ one_dvd a
  | succ m ih =>
    obtain ⟨b, rfl⟩ := hstep ((map_dvd φ (dvd_pow_self y m.succ_ne_zero)).trans hdvd)
    rw [pow_succ']
    refine mul_dvd_mul_left y (ih ?_)
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, hy ?_⟩
    rw [pow_succ', mul_left_comm (E ^ k) y b] at hc
    simpa only [map_mul, mul_assoc] using hc

/-- **Uniqueness of the `p`-power splitting.** If `p` is left-regular in a monoid and divides
neither `a` nor `b`, then `p ^ m * a = p ^ n * b` forces `m = n` and `a = b`. -/
theorem TauCeti.eq_and_eq_of_pow_mul_eq_pow_mul {M : Type*} [Monoid M] {p a b : M}
    (hp : IsLeftRegular p) {m n : ℕ} (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (h : p ^ m * a = p ^ n * b) : m = n ∧ a = b := by
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [Nat.add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc] at h
    exact (ha ⟨p ^ k * b, hp.pow m h⟩).elim
  · exact ⟨rfl, hp.pow m h⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [Nat.add_assoc, pow_add, pow_succ', mul_assoc, mul_assoc] at h
    exact (hb ⟨p ^ k * a, hp.pow n h.symm⟩).elim
