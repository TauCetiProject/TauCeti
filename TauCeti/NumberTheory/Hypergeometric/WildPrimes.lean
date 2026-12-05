/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import TauCeti.NumberTheory.Hypergeometric.GammaVector
public import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.GCDMonoid.Multiset
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.FieldTheory.Finite.Basic

/-!
# Wild primes of cyclotomic data

A prime is wild for a cyclotomic datum precisely when it divides one of its indices. These
are the characteristics excluded from the gamma-vector expression for finite hypergeometric
sums. This file identifies the wild primes with the prime divisors of the common denominator,
the prime divisors of indices where the gamma vector is nonzero, and the prime divisors of
the additive orders of parameter classes.

Cancellation in the gamma vector cannot remove a wild prime: by
`exists_dvd_gamma_ne_zero_iff`, every divisor of an index divides an index where the gamma
vector is nonzero.

Outside the wild set, a prime is a unit modulo every index and modulo the common denominator.
By Euler's theorem, the totient of the common denominator is then a positive extension degree
for which every parameter is killed by the field cardinality minus one.

## References

* F. Beukers, H. Cohen and A. Mellit, *Finite hypergeometric functions*, Pure Appl. Math. Q. 11
  (2015), §1, Theorem 1.3 and Assumption 1.4.
* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc. 69
  (2022), §10.
-/

public section

namespace TauCeti.Hypergeometric.CyclotomicData

variable (D : CyclotomicData) {p : ℕ}

/-- The wild primes: prime divisors of the cyclotomic indices on either side. -/
def wildPrimes : Finset ℕ := (D.A + D.B).toFinset.biUnion Nat.primeFactors

/-- A prime is wild when it belongs to the finite set of prime divisors of the indices. -/
def IsWild (p : ℕ) : Prop := p ∈ D.wildPrimes

instance : DecidablePred D.IsWild := fun p ↦ inferInstanceAs (Decidable (p ∈ D.wildPrimes))

@[simp]
theorem isWild_iff_mem : D.IsWild p ↔ p ∈ D.wildPrimes := (Iff.rfl)

/-- Membership in the wild set is divisibility of an index by a prime. -/
@[simp]
theorem mem_wildPrimes : p ∈ D.wildPrimes ↔ p.Prime ∧ ∃ n ∈ D.A + D.B, p ∣ n := by
  simp only [wildPrimes, Finset.mem_biUnion, Multiset.mem_toFinset, Nat.mem_primeFactors]
  constructor
  · rintro ⟨n, hn, hp, hpn, -⟩
    exact ⟨hp, n, hn, hpn⟩
  · rintro ⟨hp, n, hn, hpn⟩
    exact ⟨n, hn, hp, hpn, (D.pos n hn).ne'⟩

/-- Wildness is equivalent to being a prime divisor of an index on either side. -/
theorem isWild_iff : D.IsWild p ↔ p.Prime ∧ ∃ n ∈ D.A + D.B, p ∣ n := by
  rw [isWild_iff_mem, mem_wildPrimes]

@[simp]
theorem wildPrimes_swap : D.swap.wildPrimes = D.wildPrimes := by
  simp only [wildPrimes, swap_A, swap_B, add_comm]

@[simp]
theorem wildPrimes_default : (default : CyclotomicData).wildPrimes = ∅ := by
  simp [wildPrimes]

/-- For a prime, wildness is divisibility of the lcm of the cyclotomic indices. -/
theorem isWild_iff_dvd_lcm (hp : p.Prime) : D.IsWild p ↔ p ∣ (D.A + D.B).lcm := by
  rw [isWild_iff, and_iff_right hp, hp.prime.dvd_multiset_lcm_iff]

/-- For a prime, wildness is divisibility of the common parameter denominator. -/
theorem isWild_iff_dvd_denominator (hp : p.Prime) :
    D.IsWild p ↔ p ∣ D.toParameters.denominator := by
  rw [D.isWild_iff_dvd_lcm hp, denominator_toParameters]

/-- The wild set is exactly the prime factors of the common denominator. -/
theorem wildPrimes_eq_primeFactors_denominator :
    D.wildPrimes = D.toParameters.denominator.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero D.toParameters.denominator_pos.ne']
  by_cases hp : p.Prime
  · simp only [and_iff_right hp, ← D.isWild_iff_dvd_denominator hp, isWild_iff_mem]
  · simp [mem_wildPrimes, hp]

/-- For a prime, wildness is divisibility of an index where the gamma vector is nonzero. -/
theorem isWild_iff_exists_dvd_gamma_ne_zero (hp : p.Prime) :
    D.IsWild p ↔ ∃ n, D.gamma n ≠ 0 ∧ p ∣ n := by
  rw [D.exists_dvd_gamma_ne_zero_iff, isWild_iff, and_iff_right hp]

/-- For a prime, wildness is divisibility of the additive order of a parameter class. -/
theorem isWild_iff_exists_dvd_addOrderOf (hp : p.Prime) :
    D.IsWild p ↔ ∃ x ∈ D.toParameters.α + D.toParameters.β, p ∣ addOrderOf x := by
  rw [isWild_iff, and_iff_right hp]
  constructor
  · rintro ⟨n, hn, hpn⟩
    refine ⟨((1 / n : ℚ) : AddCircle (1 : ℚ)), ?_, ?_⟩
    · rw [toParameters_α, toParameters_β, ← primitiveClasses_add,
        coe_one_div_mem_primitiveClasses (D.pos n hn)]
      exact hn
    · simpa only [AddCircle.addOrderOf_period_div (D.pos n hn)] using hpn
  · rintro ⟨x, hx, hpx⟩
    rw [toParameters_α, toParameters_β, ← primitiveClasses_add, mem_primitiveClasses] at hx
    exact ⟨addOrderOf x, hx, hpx⟩

/-- A non-wild prime is coprime to each cyclotomic index. -/
theorem coprime_of_not_isWild (hp : p.Prime) (hw : ¬ D.IsWild p)
    {n : ℕ} (hn : n ∈ D.A + D.B) : p.Coprime n := by
  exact hp.coprime_iff_not_dvd.2 fun hpn ↦ hw (D.isWild_iff.2 ⟨hp, n, hn, hpn⟩)

/-- A non-wild prime is a unit modulo each cyclotomic index. -/
theorem isUnit_natCast_of_not_isWild (hp : p.Prime) (hw : ¬ D.IsWild p)
    {n : ℕ} (hn : n ∈ D.A + D.B) : IsUnit (p : ZMod n) :=
  (ZMod.isUnit_iff_coprime p n).2 (D.coprime_of_not_isWild hp hw hn)

/-- A prime is non-wild exactly when it is coprime to the common denominator. -/
theorem not_isWild_iff_coprime_denominator (hp : p.Prime) :
    ¬ D.IsWild p ↔ p.Coprime D.toParameters.denominator := by
  rw [isWild_iff_dvd_denominator _ hp, hp.coprime_iff_not_dvd]

/-- Every non-wild prime has a positive power congruent to one modulo the common denominator.
By Euler's theorem, the totient of the denominator is one possible exponent. -/
theorem exists_pos_denominator_dvd_pow_sub_one (hp : p.Prime) (hw : ¬ D.IsWild p) :
    ∃ f : ℕ, 0 < f ∧ D.toParameters.denominator ∣ p ^ f - 1 :=
  ⟨D.toParameters.denominator.totient, Nat.totient_pos.2 D.toParameters.denominator_pos,
    (Nat.ModEq.pow_totient ((D.not_isWild_iff_coprime_denominator hp).1 hw)).symm.dvd'⟩

end TauCeti.Hypergeometric.CyclotomicData
