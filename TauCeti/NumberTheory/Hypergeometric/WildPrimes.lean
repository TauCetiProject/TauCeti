/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import TauCeti.NumberTheory.Hypergeometric.GammaVector
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.GroupTheory.OrderOfElement

/-!
# Wild primes of cyclotomic data

A prime is wild for a cyclotomic datum precisely when it divides one of its indices. These
are the characteristics excluded from the gamma-vector expression for finite hypergeometric
sums. This file identifies the wild primes with the prime divisors of the common denominator,
the prime divisors of indices where the gamma vector is nonzero, and the prime divisors of
the additive orders of parameter classes.

Cancellation in the gamma vector cannot remove a wild prime: a largest index divisible by
that prime has gamma coefficient equal to its signed multiplicity. More generally, the same
argument works for divisibility by any natural number.

Outside the wild set, a prime is a unit modulo every index and modulo the common denominator.
Its order in the latter unit group supplies a positive extension degree for which every
parameter is killed by the field cardinality minus one.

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
  rw [isWild_iff, and_iff_right hp]
  have h (s : Multiset ℕ) : p ∣ s.lcm ↔ ∃ n ∈ s, p ∣ n := by
    induction s using Multiset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | cons n s ih => simp [hp.prime.dvd_lcm, ih]
  exact (h _).symm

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

/-- Every divisor of a cyclotomic index divides an index with nonzero gamma coefficient,
and conversely. Thus cancellation in the gamma vector loses no divisibility information. -/
theorem exists_dvd_gamma_ne_zero_iff (k : ℕ) :
    (∃ n, D.gamma n ≠ 0 ∧ k ∣ n) ↔ ∃ n ∈ D.A + D.B, k ∣ n := by
  constructor
  · rintro ⟨n, hn, hkn⟩
    obtain ⟨m, hm, hnm⟩ := D.mem_gammaSupport.1
      (by_contra fun h ↦ hn (D.gamma_eq_zero_of_notMem h))
    exact ⟨m, hm, hkn.trans hnm⟩
  · rintro ⟨a, ha, hka⟩
    let s := (D.A + D.B).toFinset.filter (k ∣ ·)
    have hs : s.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ha, hka⟩⟩
    obtain ⟨n, hn, hmax⟩ := s.exists_max_image id hs
    obtain ⟨hnAB, hkn⟩ := Finset.mem_filter.1 hn
    have hnAB' := Multiset.mem_toFinset.1 hnAB
    have hnpos := D.pos n hnAB'
    -- At a largest divisible index the Möbius sum contains only copies of that index.
    have hside (t : Multiset ℕ) (ht : t ≤ D.A + D.B) :
        ((t.filter (n ∣ ·)).map fun a ↦ ArithmeticFunction.moebius (a / n)).sum =
          (t.count n : ℤ) := by
      have hf : t.filter (n ∣ ·) = t.filter (· = n) := by
        apply Multiset.filter_congr
        intro m hm
        refine ⟨fun hnm ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
        have hmAB := Multiset.mem_of_le ht hm
        exact Nat.le_antisymm
          (hmax m (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hmAB, hkn.trans hnm⟩))
          (Nat.le_of_dvd (D.pos m hmAB) hnm)
      simp [hf, Multiset.filter_eq', Nat.div_self hnpos]
    refine ⟨n, ?_, hkn⟩
    rw [gamma_def, hside _ (Multiset.le_add_right _ _), hside _ (Multiset.le_add_left _ _)]
    rcases Multiset.mem_add.1 hnAB' with hnA | hnB
    · have hB := Multiset.count_eq_zero.2 (D.notMem_B_of_mem_A hnA)
      have hA := Multiset.count_pos.2 hnA
      simp only [hB, Nat.cast_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
      omega
    · have hA := Multiset.count_eq_zero.2 (D.notMem_A_of_mem_B hnB)
      have hB := Multiset.count_pos.2 hnB
      simp only [hA, Nat.cast_zero, zero_sub, ne_eq, neg_eq_zero, Nat.cast_eq_zero]
      omega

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
The order of its residue in the unit group is one possible exponent. -/
theorem exists_pos_denominator_dvd_pow_sub_one (hp : p.Prime) (hw : ¬ D.IsWild p) :
    ∃ f : ℕ, 0 < f ∧ D.toParameters.denominator ∣ p ^ f - 1 := by
  have : NeZero D.toParameters.denominator := ⟨D.toParameters.denominator_pos.ne'⟩
  let u := ZMod.unitOfCoprime p ((D.not_isWild_iff_coprime_denominator hp).1 hw)
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  have hu := congrArg (fun v : (ZMod D.toParameters.denominator)ˣ ↦
    (v : ZMod D.toParameters.denominator)) (pow_orderOf_eq_one u)
  have hmod : p ^ orderOf u ≡ 1 [MOD D.toParameters.denominator] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      Nat.cast_pow, Nat.cast_one] using hu
  exact hmod.symm.dvd'

end TauCeti.Hypergeometric.CyclotomicData
