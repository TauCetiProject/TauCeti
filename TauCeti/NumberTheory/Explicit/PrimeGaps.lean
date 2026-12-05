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

namespace Nat

/-- All primes at positive indices are odd, since only index zero gives `2`. -/
theorem nth_prime_mod_two_eq_one {n : ℕ} (hn : 0 < n) : nth Prime n % 2 = 1 := by
  have hbound := add_two_le_nth_prime n
  exact (prime_nth_prime n).eq_two_or_odd.resolve_left (by omega)

end Nat

namespace TauCeti

open Nat

/-- The starting primes of consecutive prime pairs that differ by `g`. -/
def firstPrimeBeforeGapSet (g : ℕ) : Set ℕ :=
  {p | ∃ n, nth Nat.Prime n = p ∧ nth Nat.Prime (n + 1) = p + g}

/-- A number belongs to `firstPrimeBeforeGapSet g` exactly when it starts a gap of size `g`. -/
@[simp] theorem mem_firstPrimeBeforeGapSet_iff {g p : ℕ} :
    p ∈ firstPrimeBeforeGapSet g ↔ ∃ n, nth Nat.Prime n = p ∧ nth Nat.Prime (n + 1) = p + g :=
  Iff.rfl

/-- The set of starts of gaps of size `g` is nonempty exactly when that gap occurs. -/
@[simp] theorem firstPrimeBeforeGapSet_nonempty_iff {g : ℕ} :
    (firstPrimeBeforeGapSet g).Nonempty ↔ ∃ n, nth Nat.Prime (n + 1) = nth Nat.Prime n + g := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨n, rfl, hn⟩ := mem_firstPrimeBeforeGapSet_iff.mp hp
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, mem_firstPrimeBeforeGapSet_iff.mpr ⟨n, rfl, hn⟩⟩

/-- The least prime whose successor prime is larger by `g`, or `0` if no such prime exists. -/
noncomputable def firstPrimeBeforeGap (g : ℕ) : ℕ :=
  sInf (firstPrimeBeforeGapSet g)

/-- When the gap occurs, `firstPrimeBeforeGap g` is the least prime starting it. -/
theorem firstPrimeBeforeGap_isLeast {g : ℕ}
    (hgap : ∃ n, nth Nat.Prime (n + 1) = nth Nat.Prime n + g) :
    IsLeast (firstPrimeBeforeGapSet g) (firstPrimeBeforeGap g) :=
  isLeast_csInf (firstPrimeBeforeGapSet_nonempty_iff.mpr hgap)

/-- The first start of a gap of size `g` is no larger than any given start. -/
theorem firstPrimeBeforeGap_le {g n : ℕ} (hgap : nth Nat.Prime (n + 1) = nth Nat.Prime n + g) :
    firstPrimeBeforeGap g ≤ nth Nat.Prime n :=
  (firstPrimeBeforeGap_isLeast ⟨n, hgap⟩).2 (mem_firstPrimeBeforeGapSet_iff.mpr ⟨n, rfl, hgap⟩)

/-- When the gap occurs, `firstPrimeBeforeGap g` is prime. -/
theorem prime_firstPrimeBeforeGap {g : ℕ}
    (hgap : ∃ n, nth Nat.Prime (n + 1) = nth Nat.Prime n + g) :
    Nat.Prime (firstPrimeBeforeGap g) := by
  obtain ⟨n, hn, _⟩ := mem_firstPrimeBeforeGapSet_iff.mp (firstPrimeBeforeGap_isLeast hgap).1
  exact hn ▸ prime_nth_prime n

-- Not a simp lemma: the zero criterion below already simplifies the negated equality.
/-- `firstPrimeBeforeGap g` is nonzero exactly when two consecutive primes differ by `g`. -/
theorem firstPrimeBeforeGap_ne_zero_iff {g : ℕ} :
    firstPrimeBeforeGap g ≠ 0 ↔ ∃ n, nth Nat.Prime (n + 1) = nth Nat.Prime n + g := by
  refine ⟨fun hne ↦ ?_, fun hgap ↦ (prime_firstPrimeBeforeGap hgap).ne_zero⟩
  apply firstPrimeBeforeGapSet_nonempty_iff.mp
  by_contra hempty
  exact hne (by rw [firstPrimeBeforeGap, Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty])

/-- A nonzero `firstPrimeBeforeGap g` and its successor prime differ by `g`. -/
theorem exists_nth_eq_firstPrimeBeforeGap {g : ℕ} (hne : firstPrimeBeforeGap g ≠ 0) :
    ∃ n, nth Nat.Prime n = firstPrimeBeforeGap g ∧
      nth Nat.Prime (n + 1) = firstPrimeBeforeGap g + g :=
  mem_firstPrimeBeforeGapSet_iff.mp
    (firstPrimeBeforeGap_isLeast (firstPrimeBeforeGap_ne_zero_iff.mp hne)).1

/-- `firstPrimeBeforeGap g` is zero exactly when no consecutive primes differ by `g`. -/
@[simp] theorem firstPrimeBeforeGap_eq_zero_iff {g : ℕ} :
    firstPrimeBeforeGap g = 0 ↔ ∀ n, nth Nat.Prime (n + 1) ≠ nth Nat.Prime n + g := by
  simpa only [not_not, not_exists] using not_congr (@firstPrimeBeforeGap_ne_zero_iff g)

/-- If the gap `g` occurs at index `n` but at no earlier index, its first occurrence
starts at the `n`th prime. -/
theorem firstPrimeBeforeGap_eq_nth {g n : ℕ}
    (hgap : nth Nat.Prime (n + 1) = nth Nat.Prime n + g)
    (hearlier : ∀ m < n, nth Nat.Prime (m + 1) ≠ nth Nat.Prime m + g) :
    firstPrimeBeforeGap g = nth Nat.Prime n := by
  refine le_antisymm (firstPrimeBeforeGap_le hgap) ?_
  have hne := firstPrimeBeforeGap_ne_zero_iff.mpr ⟨n, hgap⟩
  obtain ⟨m, hm, hnext⟩ := exists_nth_eq_firstPrimeBeforeGap hne
  rw [← hm] at hnext ⊢
  exact nth_monotone infinite_setOfPred_prime (le_of_not_gt fun h ↦ hearlier m h hnext)


/-- The first gap of size `1` starts at `2`. -/
@[simp] theorem firstPrimeBeforeGap_one : firstPrimeBeforeGap 1 = 2 := by
  calc
    firstPrimeBeforeGap 1 = nth Nat.Prime 0 :=
      firstPrimeBeforeGap_eq_nth (by simp) (fun m hm ↦ (Nat.not_lt_zero m hm).elim)
    _ = 2 := nth_prime_zero_eq_two

/-- The first gap of size `2` starts at `3`. -/
@[simp] theorem firstPrimeBeforeGap_two : firstPrimeBeforeGap 2 = 3 := by
  have hearlier (m : ℕ) (hm : m < 1) :
      nth Nat.Prime (m + 1) ≠ nth Nat.Prime m + 2 := by
    interval_cases m
    simp
  calc
    firstPrimeBeforeGap 2 = nth Nat.Prime 1 := firstPrimeBeforeGap_eq_nth (by simp) hearlier
    _ = 3 := nth_prime_one_eq_three

/-- The first gap of size `4` starts at `7`. -/
@[simp] theorem firstPrimeBeforeGap_four : firstPrimeBeforeGap 4 = 7 := by
  have hearlier (m : ℕ) (hm : m < 3) :
      nth Nat.Prime (m + 1) ≠ nth Nat.Prime m + 4 := by
    interval_cases m <;> simp
  calc
    firstPrimeBeforeGap 4 = nth Nat.Prime 3 := firstPrimeBeforeGap_eq_nth (by simp) hearlier
    _ = 7 := nth_prime_three_eq_seven

/-- No two consecutive primes have an odd gap larger than `1`. -/
theorem firstPrimeBeforeGap_eq_zero_of_odd {g : ℕ} (hg : Odd g) (hlarge : 3 ≤ g) :
    firstPrimeBeforeGap g = 0 := by
  rw [firstPrimeBeforeGap_eq_zero_iff]
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp only [Nat.zero_add, nth_prime_one_eq_three, nth_prime_zero_eq_two] at hn
    omega
  · have hp := nth_prime_mod_two_eq_one hnpos
    have hq := nth_prime_mod_two_eq_one (Nat.zero_lt_succ n)
    have hparity : nth Nat.Prime n % 2 + (nth Nat.Prime n + g) % 2 = 1 :=
      Nat.mod_two_add_add_odd_mod_two (nth Nat.Prime n) hg
    rw [← hn, hp, hq] at hparity
    omega

end TauCeti
