/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.SelbergSieve
public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.Data.Int.CardIntervalMod
import TauCeti.Data.Nat.Squarefree
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SelbergSieve.UnitWeight

/-!
# The sieve of an arithmetic progression

Sift the positive integers `n ≤ x` with `n ≡ a (mod k)` by the primes at most `z` that do not
divide `k`, with local density `1 / d` at the index `d` and approximate mass `x / k`. The divisor
sum at `d` counts the `0 < n ≤ x` in the residue class of `a` modulo `k` that are multiples of
`d`. For `x ≥ 0` and `d` coprime to `k` these form the intersection of `(0, x]` with one residue
class modulo `d k`, so the remainder is at most `2` in absolute value, uniformly in the modulus,
the class and the index; for the modulus `0` the support contains at most the number `a`. Every
prime of the progression greater than `z` survives the sieve, so the number of primes `p ≤ x`
with `p ≡ a (mod k)` is at most the sifted sum plus `⌊z⌋₊`; the sifted sum also counts composite
survivors, so this is a one-sided comparison.

The upper bounds for primes in progressions obtained from this sieve are in
`TauCeti/NumberTheory/SelbergSieve/BrunTitchmarsh.lean`.

The sieving product is `P(n, k) = ∏_{p ≤ n, p ∤ k} p`. Its divisors are coprime to `k`, and its
divisors `l ≤ n` are exactly the squarefree `1 ≤ l ≤ n` coprime to `k`.

## Main definitions

* `BoundingSieve.primeProgression k a x z`: the sieve.
* `TauCeti.SieveDistribution.primeCountAP x q a`: the number of primes in the progression up to `x`.

## Main results

* `TauCeti.Nat.coprime_of_dvd_prod_primesLE_filter`: a divisor of `P(n, k)` is coprime to `k`.
* `TauCeti.Nat.filter_le_divisors_prod_primesLE_filter`: the divisors `l ≤ n` of `P(n, k)` are
  the squarefree `1 ≤ l ≤ n` coprime to `k`.
* `TauCeti.Nat.sum_filter_le_divisors_prod_primesLE_filter`: hence a sum over them is a sum over
  the `1 ≤ l ≤ n` coprime to `k`, weighted by `μ(l)²`.
* `TauCeti.SieveDistribution.primeCountAP_eq_chebyshev_primeCountAP_natCast`: the sieve count
  agrees with the Chebyshev count for the class of any natural residue.
* `TauCeti.SieveDistribution.primeCountAP_eq_chebyshev_primeCountAP`: for nonzero modulus,
  the Chebyshev count agrees with the sieve count at the natural representative.

* `BoundingSieve.multSum_primeProgression`, `BoundingSieve.rem_primeProgression`: the divisor sum
  and the remainder at `d`, as a count of supported multiples.
* `BoundingSieve.abs_rem_primeProgression_le`: for `x ≥ 0` and `d` coprime to `k`, the remainder
  at `d` is at most `2` in absolute value, for every modulus including `0`.
* `BoundingSieve.card_primesLE_filter_modEq_le_siftedSum_primeProgression_add`:
  the number of primes `p ≤ x` with `p ≡ a (mod k)` is at most the sifted sum plus `⌊z⌋₊`.

## References

* D. R. Heath-Brown, *Lectures on sieves*, arXiv:math/0209360, §3, the second application of
  Corollary 3.1, estimates (3.5)–(3.6).
-/

public noncomputable section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace TauCeti.Nat

/-- A divisor of the product of the primes `p ≤ n` that do not divide `k` is coprime to `k`. -/
theorem coprime_of_dvd_prod_primesLE_filter {n k d : ℕ}
    (hd : d ∣ ∏ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p) : d.Coprime k := by
  refine Nat.Coprime.coprime_dvd_left hd (Nat.Coprime.prod_left fun p hp ↦ ?_)
  obtain ⟨hp, hpk⟩ := mem_filter.1 hp
  exact ((Nat.mem_primesLE.1 hp).2.coprime_iff_not_dvd).2 hpk

/-- The divisors `l ≤ n` of the product of the primes `p ≤ n` that do not divide `k` are the
squarefree `1 ≤ l ≤ n` coprime to `k`. -/
theorem filter_le_divisors_prod_primesLE_filter (n k : ℕ) :
    (∏ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p).divisors.filter (· ≤ n) =
      (Icc 1 n).filter fun l ↦ l.Coprime k ∧ Squarefree l := by
  have hs : ∀ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p.Prime := fun p hp ↦
    (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2
  have hsq := Nat.squarefree_prod_of_prime hs
  ext l
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hl, hP⟩, hln⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hl (Nat.pos_of_ne_zero hP), hln⟩,
      coprime_of_dvd_prod_primesLE_filter hl, hsq.squarefree_of_dvd hl⟩
  · rintro ⟨⟨-, hln⟩, hcop, hl⟩
    refine ⟨⟨(Nat.dvd_prod_iff_primeFactors_subset hs hl).2 fun p hp ↦ ?_, hsq.ne_zero⟩, hln⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.le_of_mem_primeFactors hp).trans hln, hpp⟩,
      hpp.coprime_iff_not_dvd.1 (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))⟩

/-- A sum over the divisors `l ≤ n` of the product of the primes `p ≤ n` that do not divide `k`
is a sum over the `1 ≤ l ≤ n` coprime to `k`, weighted by `μ(l)²`. -/
theorem sum_filter_le_divisors_prod_primesLE_filter {R : Type*} [CommRing R] (n k : ℕ)
    (g : ℕ → R) :
    ∑ l ∈ (∏ p ∈ (Nat.primesLE n).filter (¬· ∣ k), p).divisors with l ≤ n, g l =
      ∑ l ∈ Icc 1 n with l.Coprime k, (μ l : R) ^ 2 * g l := by
  rw [filter_le_divisors_prod_primesLE_filter, ← filter_filter, sum_filter]
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs with hl
  · rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hl, Int.cast_one, one_mul]
  · rw [moebius_eq_zero_of_not_squarefree hl, Int.cast_zero, zero_pow two_ne_zero, zero_mul]

end TauCeti.Nat

namespace TauCeti.SieveDistribution

/-- The number of primes `p ≤ x` such that `p ≡ a (mod q)`, with real cutoff rounded down. -/
def primeCountAP (x : ℝ) (q a : ℕ) : ℕ :=
  #((Nat.primesLE ⌊x⌋₊).filter (· ≡ a [MOD q]))

/-- The sieve progression prime count is the cardinality of the congruence filter on
`Nat.primesLE` at the natural floor of `x`. -/
theorem primeCountAP_def (x : ℝ) (q a : ℕ) :
    primeCountAP x q a = #((Nat.primesLE ⌊x⌋₊).filter (· ≡ a [MOD q])) := (rfl)

/-- Counting primes up to `x` in the natural residue `a` gives the Chebyshev count for
the class of `a` in `ZMod q`, including for modulus zero. -/
@[simp] theorem primeCountAP_eq_chebyshev_primeCountAP_natCast (x : ℝ) (q a : ℕ) :
    primeCountAP x q a = Chebyshev.primeCountAP q (a : ZMod q) x := by
  rw [primeCountAP_def, Chebyshev.primeCountAP_natCast]

/-- For a nonzero modulus `q`, counting primes up to `x` congruent to the natural representative
`a.val` modulo `q` gives the Chebyshev prime count for the class `a`. -/
theorem primeCountAP_eq_chebyshev_primeCountAP (q : ℕ) [NeZero q] (a : ZMod q) (x : ℝ) :
    primeCountAP x q a.val = Chebyshev.primeCountAP q a x := by
  rw [primeCountAP_eq_chebyshev_primeCountAP_natCast, ZMod.natCast_zmod_val]

end TauCeti.SieveDistribution

namespace BoundingSieve

/-- Sift the positive integers `n ≤ x` with `n ≡ a (mod k)` by the primes at most `z` that do not
divide `k`, with local density `1 / d` at the index `d` and approximate mass `x / k`: the
unit-weight sieve of the progression. -/
def primeProgression (k a : ℕ) (x z : ℝ) : BoundingSieve :=
  unitWeight ((Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k]))
    (∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (¬· ∣ k), p)
    (Nat.squarefree_prod_of_prime fun _ hp ↦ (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2) (x / k)

variable (k a : ℕ) (x z : ℝ)

/-- The progression sieve is supported on the positive `n ≤ x` congruent to `a` modulo `k`. -/
@[simp]
theorem primeProgression_support :
    (primeProgression k a x z).support = (Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k]) :=
  unitWeight_support _ _ _ _

/-- The progression sieve removes the primes at most its cutoff that do not divide the modulus. -/
@[simp]
theorem primeProgression_prodPrimes :
    (primeProgression k a x z).prodPrimes =
      ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (¬· ∣ k), p :=
  unitWeight_prodPrimes _ _ _ _

/-- Every member of a progression sieve has unit weight. -/
@[simp]
theorem primeProgression_weights : (primeProgression k a x z).weights = fun _ ↦ 1 :=
  unitWeight_weights _ _ _ _

/-- The main-term mass of a progression sieve is `x / k`. -/
@[simp]
theorem primeProgression_totalMass : (primeProgression k a x z).totalMass = x / k :=
  unitWeight_totalMass _ _ _ _

/-- The local density is the reciprocal of the natural index, including zero. -/
@[simp]
theorem primeProgression_nu_apply (d : ℕ) : (primeProgression k a x z).nu d = (d : ℝ)⁻¹ := by
  rw [primeProgression, unitWeight_nu, reciprocalNu_apply]

variable {k a x z}

/-- A prime divides the sieving product of a progression sieve exactly when it is at most the
cutoff and does not divide the modulus. -/
@[simp↓]
theorem prime_dvd_primeProgression_prodPrimes_iff {p : ℕ} (hp : p.Prime) :
    p ∣ (primeProgression k a x z).prodPrimes ↔ p ≤ ⌊z⌋₊ ∧ ¬p ∣ k := by
  rw [primeProgression_prodPrimes, Nat.Prime.dvd_prod_iff_mem
    (fun q hq ↦ (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2) hp, mem_filter, Nat.mem_primesLE]
  exact and_congr_left fun _ ↦ and_iff_left hp

/-- A divisor of the sieving product of a progression sieve is coprime to the modulus. -/
theorem coprime_of_dvd_primeProgression_prodPrimes {d : ℕ}
    (hd : d ∣ (primeProgression k a x z).prodPrimes) : d.Coprime k := by
  rw [primeProgression_prodPrimes] at hd
  exact TauCeti.Nat.coprime_of_dvd_prod_primesLE_filter hd

variable (k a x z) in
/-- The divisor sum of a progression sieve at `d` is the number of the positive `n ≤ x` with
`n ≡ a (mod k)` that are multiples of `d`. -/
theorem multSum_primeProgression (d : ℕ) :
    (primeProgression k a x z).multSum d =
      (#(((Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k])).filter (d ∣ ·)) : ℝ) :=
  multSum_unitWeight _ _ _ _ d

variable (k a x z) in
/-- The remainder of a progression sieve at `d` is the number of the positive `n ≤ x` with
`n ≡ a (mod k)` and `d ∣ n`, minus `x / (d k)`. -/
theorem rem_primeProgression (d : ℕ) :
    (primeProgression k a x z).rem d =
      (#(((Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k])).filter (d ∣ ·)) : ℝ) - x / (d * k) := by
  rw [primeProgression, rem_unitWeight, div_div, mul_comm (k : ℝ)]

/-- **The remainder of the progression sieve is bounded.** For `0 ≤ x` and `d` coprime to `k`,
the number of the positive `n ≤ x` with `n ≡ a (mod k)` and `d ∣ n` differs from `x / (d k)` by
at most `2`: for `d k ≠ 0` these `n` are the members of one residue class modulo `d k` in
`(0, x]`, and for `d k = 0` there is at most one of them. -/
theorem abs_rem_primeProgression_le (hx : 0 ≤ x) {d : ℕ} (hcop : d.Coprime k) :
    |(primeProgression k a x z).rem d| ≤ 2 := by
  rw [rem_primeProgression]
  rcases Nat.eq_zero_or_pos (d * k) with h0 | hdk
  · -- If `d = 0` no positive `n` is a multiple of `d`; if `k = 0` only `n = a` is congruent to `a`.
    have hcard : #(((Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k])).filter (d ∣ ·)) ≤ 1 :=
      card_le_one.2 fun m hm n hn ↦ by
        obtain ⟨hm, hdm⟩ := mem_filter.1 hm
        obtain ⟨hmI, hma⟩ := mem_filter.1 hm
        obtain ⟨hn, -⟩ := mem_filter.1 hn
        rcases Nat.mul_eq_zero.1 h0 with rfl | rfl
        · exact absurd (zero_dvd_iff.1 hdm) (mem_Ioc.1 hmI).1.ne'
        · exact (Nat.modEq_zero_iff.1 hma).trans (Nat.modEq_zero_iff.1 (mem_filter.1 hn).2).symm
    have h0' : (d : ℝ) * k = 0 := by exact_mod_cast h0
    rw [h0', div_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hcard.trans one_le_two
  set c : ℕ := (Nat.chineseRemainder hcop 0 a : ℕ)
  have hfilter : ((Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k])).filter (d ∣ ·) =
      (Ioc 0 ⌊x⌋₊).filter (· ≡ c [MOD d * k]) := by
    rw [filter_filter]
    refine filter_congr fun n _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · exact Nat.chineseRemainder_modEq_unique hcop (Nat.modEq_zero_iff_dvd.2 h2) h1
    · exact (Nat.ModEq.of_mul_left d h).trans (Nat.chineseRemainder hcop 0 a).prop.2
    · exact Nat.modEq_zero_iff_dvd.1
        ((Nat.ModEq.of_mul_right k h).trans (Nat.chineseRemainder hcop 0 a).prop.1)
  have hcount : |(#((Ioc 0 ⌊x⌋₊).filter (· ≡ c [MOD d * k])) : ℝ) -
      (⌊x⌋₊ : ℝ) / ((d * k : ℕ) : ℝ)| < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).2
      (Nat.abs_card_Ioc_filter_modEq_sub_div_lt hdk (Nat.zero_le ⌊x⌋₊) c)
    push_cast at h
    simpa using h
  have hdk' : (1 : ℝ) ≤ ((d * k : ℕ) : ℝ) := by exact_mod_cast hdk
  have hfloor : |(⌊x⌋₊ : ℝ) / ((d * k : ℕ) : ℝ) - x / ((d * k : ℕ) : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ((d * k : ℕ) : ℝ)),
      div_le_one (by linarith)]
    exact (Nat.abs_floor_sub_le hx).trans hdk'
  have hsplit : (#((Ioc 0 ⌊x⌋₊).filter (· ≡ c [MOD d * k])) : ℝ) - x / (d * k) =
      ((#((Ioc 0 ⌊x⌋₊).filter (· ≡ c [MOD d * k])) : ℝ) - (⌊x⌋₊ : ℝ) / ((d * k : ℕ) : ℝ)) +
        ((⌊x⌋₊ : ℝ) / ((d * k : ℕ) : ℝ) - x / ((d * k : ℕ) : ℝ)) := by
    rw [Nat.cast_mul]
    ring
  rw [hfilter, hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- The sifted sum of a progression sieve counts the members of the progression coprime to the
sieving product. -/
theorem siftedSum_primeProgression :
    (primeProgression k a x z).siftedSum =
      (#(((Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k])).filter
        (Nat.Coprime (primeProgression k a x z).prodPrimes)) : ℝ) := by
  rw [primeProgression_prodPrimes]
  exact siftedSum_unitWeight _ _ _ _

/-- **Primes of a progression survive its sieve, except for those at most the cutoff.** The
number of primes `p ≤ x` with `p ≡ a (mod k)` is at most the sifted sum plus `⌊z⌋₊`. No
coprimality of `a` and `k` is needed. -/
theorem card_primesLE_filter_modEq_le_siftedSum_primeProgression_add :
    (#((Nat.primesLE ⌊x⌋₊).filter (· ≡ a [MOD k])) : ℝ) ≤
      (primeProgression k a x z).siftedSum + ⌊z⌋₊ := by
  have hA : (Nat.primesLE ⌊x⌋₊).filter (· ≡ a [MOD k]) =
      ((Ioc 0 ⌊x⌋₊).filter (· ≡ a [MOD k])).filter Nat.Prime := by
    rw [Nat.primesLE_eq_filter_Ioc_zero, filter_comm]
  -- Write the sieve as a unit-weight sieve; the shared comparison of primes with the sifted sum
  -- then applies, because a prime factor of the sieving product is at most `⌊z⌋₊`.
  have hπ : (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ ⌊z⌋₊ := mod_cast Nat.primeCounting_le_self _
  rw [hA, primeProgression]
  refine (card_filter_prime_le_siftedSum_unitWeight_add _ _ _ (N := ⌊z⌋₊)
    fun p hp hdvd ↦ ?_).trans (add_le_add le_rfl hπ)
  rw [Nat.Prime.dvd_prod_iff_mem (fun q hq ↦ (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2) hp]
    at hdvd
  exact (Nat.mem_primesLE.1 (mem_filter.1 hdvd).1).1

end BoundingSieve
