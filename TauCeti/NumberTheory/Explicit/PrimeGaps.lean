/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases

/-!
# First occurrences of prime gaps

Using Mathlib's `Nat.nth` enumeration of the primes, we define `firstPrimeBeforeGap`
and determine its values for gaps `1`, `2`, `4`, and odd gaps greater than `1`.
-/

public section

namespace TauCeti

open Nat

/-- The least prime whose successor prime is larger by `g`, or `0` if no such prime exists. -/
noncomputable def firstPrimeBeforeGap (g : ℕ) : ℕ :=
  sInf {p : ℕ | ∃ n, nth Nat.Prime n = p ∧ nth Nat.Prime (n + 1) = p + g}

/-- When the gap occurs, `firstPrimeBeforeGap g` is the least prime starting it. -/
theorem firstPrimeBeforeGap_isLeast {g : ℕ}
    (hgap : ∃ n, nth Nat.Prime (n + 1) = nth Nat.Prime n + g) :
    IsLeast {p : ℕ | ∃ n, nth Nat.Prime n = p ∧ nth Nat.Prime (n + 1) = p + g}
      (firstPrimeBeforeGap g) := by
  have hnonempty : {p : ℕ | ∃ n, nth Nat.Prime n = p ∧
      nth Nat.Prime (n + 1) = p + g}.Nonempty := by
    obtain ⟨n, hn⟩ := hgap
    exact ⟨nth Nat.Prime n, n, rfl, hn⟩
  exact ⟨Nat.sInf_mem hnonempty, fun p hp => Nat.sInf_le hp⟩

/-- `firstPrimeBeforeGap g` is nonzero exactly when two consecutive primes differ by `g`. -/
@[simp] theorem firstPrimeBeforeGap_ne_zero_iff {g : ℕ} :
    firstPrimeBeforeGap g ≠ 0 ↔ ∃ n, nth Nat.Prime (n + 1) = nth Nat.Prime n + g := by
  have hzero : (0 : ℕ) ∉ {p : ℕ | ∃ n, nth Nat.Prime n = p ∧
      nth Nat.Prime (n + 1) = p + g} := by
    rintro ⟨n, hn, _⟩
    exact (prime_nth_prime n).ne_zero hn
  rw [firstPrimeBeforeGap, ne_eq, Nat.sInf_eq_zero]
  simp only [hzero, false_or, ← Set.not_nonempty_iff_eq_empty, not_not]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, n, rfl, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨nth Nat.Prime n, n, rfl, hn⟩

/-- If the gap `g` occurs at index `n` but at no earlier index, its first occurrence
starts at the `n`th prime. -/
theorem firstPrimeBeforeGap_eq_of_nth {g n : ℕ}
    (hgap : nth Nat.Prime (n + 1) = nth Nat.Prime n + g)
    (hearlier : ∀ m < n, nth Nat.Prime (m + 1) ≠ nth Nat.Prime m + g) :
    firstPrimeBeforeGap g = nth Nat.Prime n := by
  have hmem : nth Nat.Prime n ∈ {p : ℕ | ∃ m, nth Nat.Prime m = p ∧
      nth Nat.Prime (m + 1) = p + g} := ⟨n, rfl, hgap⟩
  rw [firstPrimeBeforeGap, csInf_eq_iff ⟨_, hmem⟩]
  refine ⟨hmem, ?_⟩
  rintro p ⟨m, rfl, hm⟩
  have hnm : n ≤ m := le_of_not_gt fun hmn ↦ hearlier m hmn hm
  exact (nth_strictMono infinite_setOfPred_prime).monotone hnm

/-- The first gap of size `1` starts at `2`. -/
@[simp] theorem firstPrimeBeforeGap_one : firstPrimeBeforeGap 1 = 2 := by
  calc
    firstPrimeBeforeGap 1 = nth Nat.Prime 0 :=
      firstPrimeBeforeGap_eq_of_nth (by simp) (fun m hm ↦ (Nat.not_lt_zero m hm).elim)
    _ = 2 := nth_prime_zero_eq_two

/-- The first gap of size `2` starts at `3`. -/
@[simp] theorem firstPrimeBeforeGap_two : firstPrimeBeforeGap 2 = 3 := by
  have hearlier (m : ℕ) (hm : m < 1) :
      nth Nat.Prime (m + 1) ≠ nth Nat.Prime m + 2 := by
    interval_cases m
    simp
  calc
    firstPrimeBeforeGap 2 = nth Nat.Prime 1 := firstPrimeBeforeGap_eq_of_nth (by simp) hearlier
    _ = 3 := nth_prime_one_eq_three

/-- The first gap of size `4` starts at `7`. -/
@[simp] theorem firstPrimeBeforeGap_four : firstPrimeBeforeGap 4 = 7 := by
  have hearlier (m : ℕ) (hm : m < 3) :
      nth Nat.Prime (m + 1) ≠ nth Nat.Prime m + 4 := by
    interval_cases m <;> simp
  calc
    firstPrimeBeforeGap 4 = nth Nat.Prime 3 := firstPrimeBeforeGap_eq_of_nth (by simp) hearlier
    _ = 7 := nth_prime_three_eq_seven

/-- No two consecutive primes have an odd gap larger than `1`. -/
theorem firstPrimeBeforeGap_odd_eq_zero {g : ℕ} (hg : Odd g) (hlarge : 3 ≤ g) :
    firstPrimeBeforeGap g = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := firstPrimeBeforeGap_ne_zero_iff.mp hne
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [Nat.zero_add, nth_prime_one_eq_three, nth_prime_zero_eq_two] at hn
    omega
  · have hp : nth Nat.Prime n % 2 = 1 :=
      (prime_nth_prime n).eq_two_or_odd.resolve_left
        (ne_of_gt (lt_of_lt_of_le (by omega) (add_two_le_nth_prime n)))
    have hq : nth Nat.Prime (n + 1) % 2 = 1 :=
      (prime_nth_prime (n + 1)).eq_two_or_odd.resolve_left
        (ne_of_gt (lt_of_lt_of_le (by omega) (add_two_le_nth_prime (n + 1))))
    have hparity : nth Nat.Prime n % 2 + (nth Nat.Prime n + g) % 2 = 1 :=
      Nat.mod_two_add_add_odd_mod_two (nth Nat.Prime n) hg
    rw [← hn, hp, hq] at hparity
    omega

end TauCeti
