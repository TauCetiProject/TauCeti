/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.PSeries.Sparse
import TauCeti.Data.Nat.Squarefree
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.ArithmeticFunction.MeanValue
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.Zeta
import TauCeti.NumberTheory.Mertens.Basic
import TauCeti.NumberTheory.SelbergSieve.ResidueClasses
import TauCeti.NumberTheory.SelbergSieve.UpperBound

/-!
# Selberg's upper bound for prime pairs and Brun's theorem

Fix a nonzero integer `c`. Selberg's sieve bounds the number of `n ≤ x` such that `n` and `|n - c|`
are both prime:

`#{n ≤ x : n and |n - c| prime} ≤ C 𝔖(c) x / (log x)²` for `x ≥ 0`,

with an absolute constant `C` and the local factor `𝔖(c) = ∏_{p ∣ c, p > 2} (p - 1) / (p - 2)`.
The case `c = -2` bounds the twin primes `p ≤ x` by `O(x / (log x)²)`, and the case `c = N` bounds
the representations `N = p + q` of a natural number `N` as a sum of two primes by
`O(𝔖(N) N / (log N)²)`.

The sieve removes the two classes `0` and `c` modulo each odd prime `p < y` from the integers of
`(0, x]`: an `n` with `n ≥ y` and `|n - c| ≥ y` both prime survives. This is
`BoundingSieve.ofResidueClasses` with density `ρ(p) / p`, where `ρ(p) = 2` for `p ∤ c` and
`ρ(p) = 1` for `p ∣ c`; by the Chinese remainder theorem its remainder at `d` has absolute value
at most `2^ω(d)`, so Selberg's remainder `∑_{d < y²} 3^ω(d) |r_d|` is at most
`∑_{d < y²} τ₆(d) ≤ y² (1 + 2 log y)⁵`. The diagonal mass `G(y)` contains
`∑_{n < y} μ(n)² g(n) / n` for the multiplicative `g` with `g(p) = ρ(p)` on the sieving primes,
which the binary sieve's Euler denominator bounds below by a constant times
`∏_{2 < p < y} (1 - ρ(p) / p)⁻¹`. Since `1 - 2 / p ≤ (1 - 1 / p)²`, and
`(p - 2) / (p - 1) ≤ 1 - 1 / p` at the primes dividing `c`, Mertens's theorem gives
`G(y) ≫ (log y)² / 𝔖(c)`. The level `y = x^(1/4)` then makes the remainder `O(x^(1/2) (log x)⁵)`.

Since `𝔖(c)` does not depend on `x`, the prime pairs `p, p + h` with `h ≠ 0` up to `x` number
`O(x / (log x)²)`. A dyadic decomposition turns this into Brun's theorem: the sum of `1 / p` over
these `p` converges. In particular the twin primes have a finite sum of reciprocals, in contrast
with the divergence of `∑ 1 / p` over all primes.

The classical statements carry the twin-prime constant
`C₂ = ∏_{p > 2} (1 - 1 / (p - 1)²)`. It is an absolute positive constant, so it is absorbed
into `C` here; no value of `C` is claimed.

## Main results

* `TauCeti.exists_card_filter_prime_and_prime_sub_le_div_log_sq_add`: the bound at an arbitrary
  sieving level `y ≥ 3`.
* `TauCeti.exists_card_filter_prime_and_prime_sub_le_mul_div_log_sq`:
  `#{n ≤ x : n, |n - c| prime} ≪ 𝔖(c) x / log² x`, uniformly in `c ≠ 0`.
* `TauCeti.exists_card_filter_primesLE_prime_add_two_le_mul_div_log_sq`: the twin primes up to
  `x` number `O(x / log² x)`.
* `TauCeti.exists_card_filter_primesLE_prime_sub_le_mul_div_log_sq`: the primes `p ≤ N` with
  `N - p` prime number `O(𝔖(N) N / log² N)`.
* `TauCeti.isBigO_ncard_prime_and_prime_add`: for `h ≠ 0`, the primes `p ≤ x` with `p + h`
  prime number `O(x / log² x)`.
* `TauCeti.summable_one_div_prime_and_prime_add`, `TauCeti.summable_one_div_add_prime_and_prime_add`
  and `TauCeti.summable_one_div_add_one_div_add_prime_and_prime_add`: for `h ≠ 0`, the sums of
  `1 / p`, of `1 / (p + h)` and of `1 / p + 1 / (p + h)` over the prime pairs `p, p + h` converge.
* `TauCeti.summable_one_div_prime_and_prime_add_two`,
  `TauCeti.summable_one_div_add_two_prime_and_prime_add_two` and
  `TauCeti.summable_one_div_add_one_div_add_two_prime_and_prime_add_two`: **Brun's theorem**, the
  sums of `1 / p`, of `1 / (p + 2)` and of `1 / p + 1 / (p + 2)` over the twin primes converge.

## References

* D. R. Heath-Brown, *Lectures on sieves*, §3, Corollary 3.2, Theorems 3.1–3.2 and
  Corollary 3.3 (Brun).
* H. Halberstam and H.-E. Richert, *Sieve Methods*, Theorem 3.11 and Corollary 3.11.2.
-/

public section

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TauCeti

/-- The odd primes below `y`: the sieving primes of the prime-pair sieve. -/
private def oddPrimesBelow (y : ℕ) : Finset ℕ := {p ∈ Nat.primesBelow y | p ≠ 2}

private theorem mem_oddPrimesBelow {y p : ℕ} : p ∈ oddPrimesBelow y ↔ p.Prime ∧ p < y ∧ p ≠ 2 := by
  simp only [oddPrimesBelow, mem_filter, Nat.mem_primesBelow]
  tauto

private theorem prime_of_mem_oddPrimesBelow {y : ℕ} : ∀ p ∈ oddPrimesBelow y, p.Prime :=
  fun _ hp ↦ (mem_oddPrimesBelow.1 hp).1

private theorem card_pair_lt {c : ℤ} {y : ℕ} :
    ∀ p ∈ oddPrimesBelow y, #({0, (c : ZMod p)} : Finset (ZMod p)) < p := fun _ hp ↦ by
  obtain ⟨hp, -, h2⟩ := mem_oddPrimesBelow.1 hp
  have := hp.two_le
  exact card_le_two.trans_lt (by omega)

private theorem card_pair_eq_two {c : ℤ} {p : ℕ} (h : ¬(p : ℤ) ∣ c) :
    #({0, (c : ZMod p)} : Finset (ZMod p)) = 2 :=
  card_pair fun h0 ↦ h ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0.symm)

private theorem card_pair_eq_one {c : ℤ} {p : ℕ} (h : (p : ℤ) ∣ c) :
    #({0, (c : ZMod p)} : Finset (ZMod p)) = 1 := by
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd c p).2 h]
  simp

/-- The sieve removing the classes `0` and `c` modulo the odd primes below `y` from the integers
of `(0, x]`, with unit weights and approximate mass `x`. -/
private noncomputable def pairSieve (c : ℤ) (x : ℝ) (y : ℕ) : BoundingSieve :=
  BoundingSieve.ofResidueClasses (Ioc 0 ⌊x⌋₊) (fun n ↦ (n : ℤ)) 1 (fun _ _ ↦ zero_le_one)
    (oddPrimesBelow y) prime_of_mem_oddPrimesBelow (fun p ↦ {0, (c : ZMod p)}) card_pair_lt x

private theorem pairSieve_prodPrimes (c : ℤ) (x : ℝ) (y : ℕ) :
    (pairSieve c x y).prodPrimes = ∏ p ∈ oddPrimesBelow y, p := by
  rw [pairSieve, BoundingSieve.ofResidueClasses_prodPrimes,
    filter_true_of_mem fun p _ ↦ ⟨0, mem_insert_self _ _⟩]

private theorem pairSieve_nu_apply (c : ℤ) (x : ℝ) (y : ℕ) {d : ℕ} (hd : d ≠ 0) :
    (pairSieve c x y).nu d =
      ∏ p ∈ d.primeFactors, (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) / p := by
  rw [pairSieve, BoundingSieve.ofResidueClasses_nu, prodPrimeFactors_apply hd]

private theorem pairSieve_siftedSum (c : ℤ) (x : ℝ) (y : ℕ) :
    (pairSieve c x y).siftedSum =
      #{n ∈ Ioc 0 ⌊x⌋₊ | ∀ p ∈ oddPrimesBelow y,
        (n : ZMod p) ∉ ({0, (c : ZMod p)} : Finset (ZMod p))} := by
  rw [pairSieve, BoundingSieve.siftedSum_ofResidueClasses]
  simp only [Pi.one_apply, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast congrArg card (filter_congr fun a _ ↦ by norm_cast)

/-- An `n ≥ y` such that `n` and `|n - c| ≥ y` are prime survives the sieve; the
pairs not of this form have `n < y` or `|n - c| < y`, and there are at most `3y` of them. -/
private theorem card_filter_prime_and_prime_sub_le_siftedSum_add (c : ℤ) (x : ℝ) (y : ℕ) :
    (#{n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} : ℝ) ≤
      (pairSieve c x y).siftedSum + 3 * y := by
  rw [pairSieve_siftedSum]
  set A := Ioc 0 ⌊x⌋₊
  set S := {n ∈ A | ∀ p ∈ oddPrimesBelow y,
    (n : ZMod p) ∉ ({0, (c : ZMod p)} : Finset (ZMod p))}
  have hsub : {n ∈ A | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} ⊆
      (S ∪ range y) ∪ {n ∈ A | |((n : ℕ) : ℤ) - c| < y} := by
    intro n hn
    obtain ⟨hnA, hn, hnc⟩ := mem_filter.1 hn
    by_cases hny : n < y
    · exact mem_union_left _ (mem_union_right _ (mem_range.2 hny))
    by_cases hcy : |(n : ℤ) - c| < y
    · exact mem_union_right _ (mem_filter.2 ⟨hnA, hcy⟩)
    refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hnA, fun p hp hmem ↦ ?_⟩))
    obtain ⟨hpp, hpy, -⟩ := mem_oddPrimesBelow.1 hp
    rcases mem_insert.1 hmem with h0 | hc
    · -- `p ∣ n`, so `p = n`, which is not below `y`.
      have hpn : p ∣ n := (ZMod.natCast_eq_zero_iff n p).1 h0
      exact hny ((Nat.prime_dvd_prime_iff_eq hpp hn).1 hpn ▸ hpy)
    · -- `p ∣ n - c`, so `p = |n - c|`, which is not below `y`.
      have h' : ((c : ℤ) : ZMod p) = (((n : ℤ)) : ZMod p) := by
        rw [Int.cast_natCast]
        exact (mem_singleton.1 hc).symm
      have hdvd := Int.natCast_dvd.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub c n p).1 h')
      have hpc := (Nat.prime_dvd_prime_iff_eq hpp hnc).1 hdvd
      refine hcy ?_
      rw [← Int.natCast_natAbs, ← hpc]
      exact_mod_cast hpy
  have h1 := card_le_card hsub
  have h2 := card_union_le (S ∪ range y) {n ∈ A | |((n : ℕ) : ℤ) - c| < y}
  have h3 := card_union_le S (range y)
  -- The `n` with `|n - c| < y` lie in the `2y - 1` integers of `(c - y, c + y)`.
  have h4 : #{n ∈ A | |((n : ℕ) : ℤ) - c| < y} ≤ 2 * y := by
    calc #{n ∈ A | |((n : ℕ) : ℤ) - c| < y} ≤ #(Ioo (c - y) (c + y)) := by
          refine card_le_card_of_injOn (fun n : ℕ ↦ (n : ℤ)) (by
            intro n hn
            have h := abs_lt.1 (mem_filter.1 hn).2
            simp only [coe_Ioo, Set.mem_Ioo]
            constructor <;> linarith) fun a _ b _ h ↦ Nat.cast_injective h
      _ ≤ 2 * y := by
          rw [Int.card_Ioo]
          omega
  rw [card_range] at h3
  have : #{n ∈ A | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} ≤ #S + 3 * y := by omega
  exact_mod_cast this

/-- The remainder of the prime-pair sieve at level `y`: by the Chinese remainder theorem
`|r_d| ≤ 2^ω(d)`, and `6^ω(d) ≤ τ₆(d)`. -/
private theorem sum_three_pow_mul_abs_rem_pairSieve_le (c : ℤ) {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    ∑ d ∈ (pairSieve c x y).prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < (y : ℝ) ^ 2),
        (3 : ℝ) ^ ω d * |(pairSieve c x y).rem d| ≤
      (y : ℝ) ^ 2 * (1 + 2 * Real.log y) ^ 5 := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [filter_false_of_mem fun d _ ↦ by norm_num]
    simp
  have hz2 : (1 : ℝ) ≤ (y : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hy)
  calc _ ≤ ∑ d ∈ (pairSieve c x y).prodPrimes.divisors.filter
          (fun d : ℕ ↦ (d : ℝ) < (y : ℝ) ^ 2), ((ζ ^ 6 : ArithmeticFunction ℕ) d : ℝ) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hdP := Nat.dvd_of_mem_divisors (mem_filter.1 hd).1
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.1 hd).1).ne'
        have hrem : |(pairSieve c x y).rem d| ≤ (2 : ℝ) ^ ω d := by
          have h := BoundingSieve.abs_rem_ofResidueClasses_Ioc_floor_le (oddPrimesBelow y)
            prime_of_mem_oddPrimesBelow (fun p ↦ {0, (c : ZMod p)}) card_pair_lt x 0 hx (d := d)
          simp only [zero_add] at h
          refine (h hdP).trans ?_
          rw [cardDistinctFactors_eq_card_primeFactors]
          exact_mod_cast prod_le_pow_card _ _ _ fun p _ ↦ card_le_two
        calc (3 : ℝ) ^ ω d * |(pairSieve c x y).rem d| ≤ 3 ^ ω d * 2 ^ ω d := by gcongr
          _ = ((6 ^ ω d : ℕ) : ℝ) := by
            rw [← mul_pow]
            norm_num
          _ ≤ _ := by exact_mod_cast pow_cardDistinctFactors_le_zeta_pow 6 hd0
    _ ≤ ∑ n ∈ Ioc 0 ⌊(y : ℝ) ^ 2⌋₊, ((ζ ^ 6 : ArithmeticFunction ℕ) n : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun _ _ _ ↦ by positivity
        obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
        exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hdP, Nat.le_floor hdz.le⟩
    _ ≤ (y : ℝ) ^ 2 * (1 + Real.log ((y : ℝ) ^ 2)) ^ (6 - 1) :=
        ArithmeticFunction.sum_Ioc_zeta_pow_le_mul_one_add_log_pow 6 hz2
    _ = _ := by
        rw [Real.log_pow]
        norm_num

/-- The squarefree sum `∑_{n < y} μ(n)² g(n) / n`, for the multiplicative `g` taking the value
`ρ(p)` at the sieving primes and `0` at the other primes, is part of the diagonal mass. -/
private theorem sum_moebius_sq_mul_div_le_diagonalMass (c : ℤ) (x : ℝ) (y : ℕ) :
    ∑ n ∈ Ioc 0 (y - 1), (μ n : ℝ) ^ 2 *
        (prodPrimeFactors fun p ↦ if p ∈ oddPrimesBelow y then
          (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) else 0) n / n ≤
      (pairSieve c x y).diagonalMass y := by
  set s := pairSieve c x y
  set f : ℕ → ℝ := fun p ↦ if p ∈ oddPrimesBelow y then
    (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) else 0
  have hP := pairSieve_prodPrimes c x y
  -- A squarefree `n` divides the sieving product exactly when its primes are sieving primes.
  have hdvd {n : ℕ} (hsq : Squarefree n) :
      n ∣ s.prodPrimes ↔ n.primeFactors ⊆ oddPrimesBelow y := by
    rw [hP, Nat.dvd_prod_iff_primeFactors_subset prime_of_mem_oddPrimesBelow hsq]
  calc _ = ∑ n ∈ Ioc 0 (y - 1) with n ∣ s.prodPrimes, s.nu n := by
        rw [sum_filter]
        refine sum_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := (mem_Ioc.1 hn).1.ne'
        split_ifs with hnP
        · have hsq := s.squarefree_of_dvd_prodPrimes hnP
          have hsub := (hdvd hsq).1 hnP
          rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hsq, Int.cast_one, one_mul,
            prodPrimeFactors_apply hn0, pairSieve_nu_apply c x y hn0, prod_div_distrib]
          congr 1
          · exact prod_congr rfl fun p hp ↦ ite_eq_left (hsub hp)
          · rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        · by_cases hsq : Squarefree n
          · obtain ⟨p, hp, hpQ⟩ := not_subset.1 fun h ↦ hnP ((hdvd hsq).2 h)
            rw [prodPrimeFactors_apply hn0, prod_eq_zero hp (ite_eq_right hpQ), mul_zero, zero_div]
          · rw [moebius_eq_zero_of_not_squarefree hsq]
            simp
    _ ≤ ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < y), s.nu d := by
        refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun d hd _ ↦
          (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors (mem_filter.1 hd).1)).le
        obtain ⟨hnI, hnP⟩ := mem_filter.1 hn
        refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hnP, s.prodPrimes_ne_zero⟩, ?_⟩
        have : n < y := by have := mem_Ioc.1 hnI; omega
        exact_mod_cast this
    _ ≤ s.diagonalMass y := by
        rw [BoundingSieve.diagonalMass_def]
        refine sum_le_sum fun d hd ↦ ?_
        have hdP := Nat.dvd_of_mem_divisors (mem_filter.1 hd).1
        rw [BoundingSieve.selbergTerms_apply]
        refine le_mul_of_one_le_right (s.nu_pos_of_dvd_prodPrimes hdP).le
          (one_le_prod₀ fun p hp ↦ ?_)
        have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hdP
        have hp := Nat.prime_of_mem_primeFactors hp
        exact one_le_inv₀ (sub_pos.2 (s.nu_lt_one_of_prime p hp hpP)) |>.2
          (sub_le_self _ (s.nu_pos_of_prime p hp hpP).le)

/-- The local comparison at an odd prime: `(1 - 1/p)⁻² ≤ (1 - 2/p)⁻¹`, and
`(1 - 1/p)⁻² (p - 2) / (p - 1) ≤ (1 - 1/p)⁻¹`. -/
private theorem inv_one_sub_inv_sq_mul_le (c : ℤ) {p : ℕ} (hp : 3 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 * (if (p : ℤ) ∣ c then ((p : ℝ) - 2) / (p - 1) else 1) ≤
      (1 - (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) / p)⁻¹ := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hu : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))
  split_ifs with h
  · rw [card_pair_eq_one h, Nat.cast_one, ← inv_eq_one_div]
    have hle : ((p : ℝ) - 2) / (p - 1) ≤ 1 - (p : ℝ)⁻¹ := by
      rw [show 1 - (p : ℝ)⁻¹ = (p - 1) / p by field_simp,
        div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 * (((p : ℝ) - 2) / (p - 1))
        ≤ (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 * (1 - (p : ℝ)⁻¹) := by gcongr
      _ = (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [sq, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]
  · rw [card_pair_eq_two h, mul_one, inv_pow, Nat.cast_ofNat]
    refine inv_anti₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith) ?_
    have : (1 - (p : ℝ)⁻¹) ^ 2 = 1 - 2 / p + ((p : ℝ)⁻¹) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg ((p : ℝ)⁻¹)]

/-- An odd prime factor of `c` is at least `3`. -/
private theorem three_le_of_mem_primeFactors_filter_ne_two {c : ℤ} {p : ℕ}
    (hp : p ∈ c.natAbs.primeFactors.filter (· ≠ 2)) : (3 : ℝ) ≤ p := by
  obtain ⟨hp, h2⟩ := mem_filter.1 hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  exact_mod_cast (by omega : 3 ≤ p)

/-- The local factor `𝔖(c) = ∏_{p ∣ c, p ≠ 2} (p - 1) / (p - 2)` is at least one. -/
private theorem one_le_prod_primeFactors_sub_one_div_sub_two (c : ℤ) :
    1 ≤ ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2) := by
  refine one_le_prod₀ fun p hp ↦ ?_
  have := three_le_of_mem_primeFactors_filter_ne_two hp
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Extending the product of `(p - 2) / (p - 1) ≤ 1` over the odd primes `p ∣ c` with `p ≤ w` to
all odd primes `p ∣ c` decreases it. -/
private theorem prod_primeFactors_sub_two_div_sub_one_le_prod_ite {c : ℤ} (hc : c ≠ 0) (w : ℕ) :
    ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 2) / (p - 1) ≤
      ∏ p ∈ Nat.primesLE w with (2 : ℝ) < ((p : ℕ) : ℝ),
        (if (p : ℤ) ∣ c then ((p : ℝ) - 2) / (p - 1) else 1) := by
  rw [← prod_filter]
  refine prod_le_prod_of_subset_of_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp _ ↦ ?_
  · obtain ⟨hpS, hpc⟩ := mem_filter.1 hp
    obtain ⟨hpw, h2p⟩ := mem_filter.1 hpS
    have h2p : 2 < p := by exact_mod_cast h2p
    exact mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨(Nat.mem_primesLE.1 hpw).2,
      Int.natCast_dvd.1 hpc, Int.natAbs_ne_zero.2 hc⟩, by omega⟩
  · have := three_le_of_mem_primeFactors_filter_ne_two hp
    exact div_nonneg (by linarith) (by linarith)
  · have := three_le_of_mem_primeFactors_filter_ne_two hp
    rw [div_le_one (by linarith)]
    linarith

/-- **The Euler product of the prime-pair sieve.** If `∏_{2 < p ≤ w} (1 - 1/p) ≤ c₂ / log w`,
then `∏_{2 < p ≤ w} (1 - ρ(p) / p)⁻¹ ≥ (log w / c₂)² / 𝔖(c)`, where `ρ(p) = #{0, c mod p}` and
`1 / 𝔖(c) = ∏_{p ∣ c, p ≠ 2} (p - 2) / (p - 1)`. -/
private theorem div_sq_mul_prod_le_prod_inv_one_sub_card_div {c : ℤ} (hc : c ≠ 0) {w : ℕ}
    {c₂ : ℝ}
    (h : ∏ p ∈ Nat.primesLE w with p ∉ ({2} : Finset ℕ), (1 - (p : ℝ)⁻¹) ≤ c₂ / Real.log w) :
    (Real.log w / c₂) ^ 2 *
        ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 2) / (p - 1) ≤
      ∏ p ∈ Nat.primesLE w with (2 : ℝ) < ((p : ℕ) : ℝ),
        (1 - (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) / p)⁻¹ := by
  set S := {p ∈ Nat.primesLE w | (2 : ℝ) < ((p : ℕ) : ℝ)}
  have hS (p : ℕ) (hp : p ∈ S) : (3 : ℝ) ≤ p := by
    obtain ⟨-, h2p⟩ := mem_filter.1 hp
    have h2p : 2 < p := by exact_mod_cast h2p
    exact_mod_cast (by omega : 3 ≤ p)
  -- Mertens's bound with the prime `2` omitted, inverted.
  have hpos : 0 < ∏ p ∈ Nat.primesLE w with p ∉ ({2} : Finset ℕ), (1 - (p : ℝ)⁻¹) :=
    prod_pos fun p hp ↦ sub_pos.2 (inv_lt_one_of_one_lt₀
      (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2.one_lt))
  have hmain : Real.log w / c₂ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hS2 : S = {p ∈ Nat.primesLE w | p ∉ ({2} : Finset ℕ)} := filter_congr fun p hp ↦ by
      have := (Nat.mem_primesLE.1 hp).2.two_le
      rw [mem_singleton, Nat.ofNat_lt_cast]
      omega
    rw [hS2, prod_inv_distrib, ← inv_div]
    exact inv_anti₀ hpos h
  have hlogw : 0 ≤ Real.log w / c₂ := by
    rw [← inv_div]
    exact (inv_pos.2 (hpos.trans_le h)).le
  have hK'0 : 0 ≤ ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 2) / (p - 1) :=
    prod_nonneg fun p hp ↦ by
      have := three_le_of_mem_primeFactors_filter_ne_two hp
      exact div_nonneg (by linarith) (by linarith)
  calc _ ≤ (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹) ^ 2 *
          ∏ p ∈ S, (if (p : ℤ) ∣ c then ((p : ℝ) - 2) / (p - 1) else 1) :=
        mul_le_mul (pow_le_pow_left₀ hlogw hmain 2)
          (prod_primeFactors_sub_two_div_sub_one_le_prod_ite hc w) hK'0 (sq_nonneg _)
    _ = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 *
          (if (p : ℤ) ∣ c then ((p : ℝ) - 2) / (p - 1) else 1) := by
        rw [prod_mul_distrib, prod_pow]
    _ ≤ _ := by
        refine prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
        · have := hS p hp
          split_ifs
          · exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
          · positivity
        · have := hS p hp
          exact inv_one_sub_inv_sq_mul_le c (by exact_mod_cast this)

/-- **The diagonal mass against the Euler product.** By the binary sieve's Euler denominator,
there is an absolute `c₀ > 0` with `c₀ ∏_{2 < p < y} (1 - ρ(p) / p)⁻¹ ≤ G(y)` for every `c`, every
`x` and every level `y ≥ 2`, where `ρ(p) = #{0, c mod p}`. -/
private theorem exists_pos_mul_prod_le_diagonalMass :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℤ, ∀ x : ℝ, ∀ y : ℕ, 2 ≤ y →
      c₀ * ∏ p ∈ Nat.primesLE (y - 1) with (2 : ℝ) < ((p : ℕ) : ℝ),
          (1 - (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) / p)⁻¹ ≤
        (pairSieve c x y).diagonalMass y := by
  obtain ⟨c₀, hc₀, hden⟩ := exists_pos_mul_prod_one_sub_div_inv_le_sum_moebius_sq_mul_div 2
  refine ⟨c₀, hc₀, fun c x y hy ↦ ?_⟩
  set Q := oddPrimesBelow y
  -- The multiplicative `g` with `g(p) = ρ(p)` at the sieving primes and `0` elsewhere.
  set g : ArithmeticFunction ℝ := prodPrimeFactors fun p ↦ if p ∈ Q then
    (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) else 0
  have hgp (p : ℕ) (hp : p.Prime) :
      g p = if p ∈ Q then (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) else 0 :=
    prodPrimeFactors_apply_prime _ hp
  have hg0 (p : ℕ) (hp : p.Prime) : 0 ≤ g p := by
    rw [hgp p hp]
    split_ifs <;> positivity
  have hg2 (p : ℕ) (hp : p.Prime) : g p ≤ 2 := by
    rw [hgp p hp]
    split_ifs
    · exact_mod_cast card_le_two
    · norm_num
  have h1 := hden g (IsMultiplicative.prodPrimeFactors _) hg0 hg2 (y - 1 : ℕ)
    (by exact_mod_cast (by omega : 1 ≤ y - 1))
  rw [Nat.floor_natCast] at h1
  -- On the odd primes `p < y`, which are the sieving primes, `g p = ρ(p)`.
  have hgS : ∏ p ∈ Nat.primesLE (y - 1) with (2 : ℝ) < ((p : ℕ) : ℝ), (1 - g p / p)⁻¹ =
      ∏ p ∈ Nat.primesLE (y - 1) with (2 : ℝ) < ((p : ℕ) : ℝ),
        (1 - (#({0, (c : ZMod p)} : Finset (ZMod p)) : ℝ) / p)⁻¹ := by
    refine prod_congr rfl fun p hp ↦ ?_
    obtain ⟨hpw, h2p⟩ := mem_filter.1 hp
    obtain ⟨hpw, hpp⟩ := Nat.mem_primesLE.1 hpw
    have h2p : 2 < p := by exact_mod_cast h2p
    rw [hgp p hpp, ite_eq_left (mem_oddPrimesBelow.2 ⟨hpp, by omega, by omega⟩)]
  rw [← hgS]
  exact h1.trans (sum_moebius_sq_mul_div_le_diagonalMass c x y)

/-- **The diagonal mass of the prime-pair sieve.** There is an absolute `B` with
`(log (y - 1))² ≤ B 𝔖(c) G(y)` for every `c ≠ 0`, every `x` and every level `y`; for `y ≤ 2` the
left side is `0`. -/
private theorem exists_log_sq_le_mul_diagonalMass :
    ∃ B : ℝ, 0 < B ∧ ∀ c : ℤ, c ≠ 0 → ∀ x : ℝ, ∀ y : ℕ,
      Real.log ((y : ℝ) - 1) ^ 2 ≤
        B * (∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)) *
          (pairSieve c x y).diagonalMass y := by
  obtain ⟨c₀, hc₀, hG⟩ := exists_pos_mul_prod_le_diagonalMass
  obtain ⟨c₁, c₂, -, hc₂, hmert⟩ := exists_pos_prod_primesLE_filter_notMem_one_sub_inv_bounds {2}
  refine ⟨c₂ ^ 2 / c₀, by positivity, fun c hc x y ↦ ?_⟩
  have hK : 0 ≤ ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2) :=
    zero_le_one.trans (one_le_prod_primeFactors_sub_one_div_sub_two c)
  rcases lt_or_ge y 3 with hy | hy
  · have hG0 : 0 ≤ (pairSieve c x y).diagonalMass y := by
      rw [BoundingSieve.diagonalMass_def]
      exact sum_nonneg fun d hd ↦
        ((pairSieve c x y).selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.1 hd).1)).le
    have hlog : Real.log ((y : ℝ) - 1) = 0 := by interval_cases y <;> norm_num
    rw [hlog, sq, mul_zero]
    positivity
  set w : ℕ := y - 1
  have hw : (w : ℝ) = (y : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast (by omega : 2 ≤ w)
  have h3 := div_sq_mul_prod_le_prod_inv_one_sub_card_div hc
    (by simpa only [Nat.floor_natCast] using (hmert w hw2).2)
  -- `𝔖(c)` and `∏_{p ∣ c, p ≠ 2} (p - 2) / (p - 1)` are reciprocal.
  set K := ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)
  set K' := ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 2) / (p - 1)
  have hKK' : K * K' = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp ↦ ?_
    obtain ⟨hp, h2⟩ := mem_filter.1 hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    rw [div_mul_div_comm, mul_comm, div_self (by nlinarith)]
  -- Assemble: `(log w)² = c₂² K ((log w / c₂)² K') ≤ c₂² K G / c₀`.
  have hG' : c₀ * ((Real.log w / c₂) ^ 2 * K') ≤ (pairSieve c x y).diagonalMass y :=
    (mul_le_mul_of_nonneg_left h3 hc₀.le).trans (hG c x y (by omega))
  rw [← hw]
  calc Real.log w ^ 2 = c₂ ^ 2 * K * ((Real.log w / c₂) ^ 2 * K') := by
        rw [show c₂ ^ 2 * K * ((Real.log w / c₂) ^ 2 * K') =
          (K * K') * Real.log w ^ 2 by field_simp, hKK', one_mul]
    _ ≤ c₂ ^ 2 * K * ((pairSieve c x y).diagonalMass y / c₀) := by
        gcongr
        rw [le_div_iff₀ hc₀, mul_comm]
        exact hG'
    _ = c₂ ^ 2 / c₀ * K * (pairSieve c x y).diagonalMass y := by ring

/-- **Selberg's sieve for prime pairs at level `y`.** There is an absolute constant `B` such that
for every `c ≠ 0`, every real `x ≥ 0` and every level `y ≥ 3`, the number of `n ≤ x` with `n` and
`|n - c|` prime is at most `B 𝔖(c) x / (log (y - 1))² + y² (1 + 2 log y)⁵ + 3y`, where
`𝔖(c) = ∏_{p ∣ c, p ≠ 2} (p - 1) / (p - 2)`. -/
theorem exists_card_filter_prime_and_prime_sub_le_div_log_sq_add :
    ∃ B : ℝ, 0 < B ∧ ∀ c : ℤ, c ≠ 0 → ∀ x : ℝ, 0 ≤ x → ∀ y : ℕ, 3 ≤ y →
      (#{n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} : ℝ) ≤
        B * (∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)) * x /
            Real.log ((y : ℝ) - 1) ^ 2 +
          (y : ℝ) ^ 2 * (1 + 2 * Real.log y) ^ 5 + 3 * y := by
  obtain ⟨B, hB, hmass⟩ := exists_log_sq_le_mul_diagonalMass
  refine ⟨B, hB, fun c hc x hx y hy ↦ ?_⟩
  set s := pairSieve c x y
  set K := ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)
  have hy1 : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
  have hG : 0 < s.diagonalMass y := s.diagonalMass_pos hy1
  have hL : 0 < Real.log ((y : ℝ) - 1) ^ 2 := by
    have : (2 : ℝ) ≤ (y : ℝ) - 1 := by
      have : (3 : ℝ) ≤ y := by exact_mod_cast hy
      linarith
    exact pow_pos (Real.log_pos (by linarith)) 2
  have hmain : s.totalMass / s.diagonalMass y ≤ B * K * x / Real.log ((y : ℝ) - 1) ^ 2 := by
    have htm : s.totalMass = x := BoundingSieve.ofResidueClasses_totalMass _ _ _ _ _ _ _ _ _
    rw [htm, div_le_div_iff₀ hG hL]
    nlinarith [mul_le_mul_of_nonneg_left (hmass c hc x y) hx]
  calc _ ≤ s.siftedSum + 3 * y := card_filter_prime_and_prime_sub_le_siftedSum_add c x y
    _ ≤ (s.totalMass / s.diagonalMass y +
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < (y : ℝ) ^ 2),
            (3 : ℝ) ^ ω d * |s.rem d|) + 3 * y :=
        add_le_add_left (s.siftedSum_le_totalMass_div_diagonalMass_add_sum_three_pow hy1) _
    _ ≤ _ := add_le_add_left (add_le_add hmain
        (sum_three_pow_mul_abs_rem_pairSieve_le c hx y)) _

/-- The remainder at a level `y ≤ x^(1/4)`: if `2 ≤ log x ≤ x^(1/14) / 2`, then
`y² (1 + 2 log y)⁵ + 3y ≤ x / log² x`. -/
private theorem sq_mul_one_add_two_mul_log_pow_add_le {x : ℝ} {y : ℕ} (hx : 0 < x)
    (hyx : (y : ℝ) ≤ x ^ (1 / 4 : ℝ)) (hL2 : 2 ≤ Real.log x)
    (hlog : Real.log x ≤ 1 / 2 * x ^ (1 / 14 : ℝ)) :
    (y : ℝ) ^ 2 * (1 + 2 * Real.log y) ^ 5 + 3 * y ≤ x / Real.log x ^ 2 := by
  set L := Real.log x
  set v := x ^ (1 / 2 : ℝ)
  have hy0 : 0 ≤ Real.log y := Real.log_natCast_nonneg y
  have hyy : (y : ℝ) ≤ (y : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero y
  have hvu : v = (x ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num [v]
  have hxv : x = v ^ 2 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  -- `y² ≤ v`, `y ≤ v` and `1 + 2 log y ≤ 1 + L / 2 ≤ L`.
  have h1 : (y : ℝ) ^ 2 ≤ v := by rw [hvu]; gcongr
  have hlogy : 1 + 2 * Real.log y ≤ L := by
    have : Real.log y ≤ L / 4 := by
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · rw [Nat.cast_zero, Real.log_zero]
        linarith
      have h := Real.log_le_log (by exact_mod_cast hy) hyx
      rwa [Real.log_rpow hx, one_div, inv_mul_eq_div] at h
    linarith
  have hL5 : 1 ≤ L ^ 5 := one_le_pow₀ (by linarith)
  have h2 : (1 + 2 * Real.log y) ^ 5 ≤ L ^ 5 :=
    pow_le_pow_left₀ (by linarith) hlogy 5
  have h3 : (y : ℝ) ≤ v * L ^ 5 := by nlinarith
  have h4 : (y : ℝ) ^ 2 * (1 + 2 * Real.log y) ^ 5 ≤ v * L ^ 5 :=
    mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (by nlinarith)
  -- `L⁷ ≤ v / 128`, so `4 v L⁵ ≤ x / L²`.
  have hL7 : L ^ 7 ≤ v / 128 := by
    have h := pow_le_pow_left₀ (by linarith) hlog 7
    have hpow : (x ^ (1 / 14 : ℝ)) ^ 7 = v := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num [v]
    rw [mul_pow, hpow] at h
    linarith
  rw [le_div_iff₀ (by positivity)]
  have : 4 * v * L ^ 5 * L ^ 2 = 4 * v * L ^ 7 := by ring
  nlinarith

/-- With the level `y = ⌊x^(1/4)⌋`, the bound at level `y` is at most `(64 B + 1) 𝔖(c) x / log² x`
once `x ≥ 256` and `log x ≤ x^(1/14) / 2`. -/
private theorem level_bound_le {B K x : ℝ} (hB : 0 < B) (hK : 1 ≤ K) (hx : 256 ≤ x)
    (hlog : Real.log x ≤ 1 / 2 * x ^ (1 / 14 : ℝ)) :
    3 ≤ ⌊x ^ (1 / 4 : ℝ)⌋₊ ∧
      B * K * x / Real.log ((⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ) - 1) ^ 2 +
          (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ 2 * (1 + 2 * Real.log ⌊x ^ (1 / 4 : ℝ)⌋₊) ^ 5 +
            3 * ⌊x ^ (1 / 4 : ℝ)⌋₊ ≤
        (64 * B + 1) * K * x / Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  set t := x ^ (1 / 8 : ℝ)
  set u := x ^ (1 / 4 : ℝ)
  set y := ⌊u⌋₊
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have hut : u = t ^ 2 := by
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num [u]
  have ht8 : x = t ^ 8 := by
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  -- `t = x^(1/8) ≥ 2`, so `u = t² ≥ 4` and `y - 1 > t² - 2 ≥ t`.
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ^ 8 < 2 ^ 8 := pow_lt_pow_left₀ (lt_of_not_ge h) ht0.le (by norm_num)
    linarith
  have hyu : (y : ℝ) ≤ u := Nat.floor_le (by nlinarith)
  have huy : u < y + 1 := Nat.lt_floor_add_one u
  have hy3 : 3 ≤ y := by
    have : (3 : ℝ) < y := by nlinarith
    exact_mod_cast this.le
  refine ⟨hy3, ?_⟩
  set L := Real.log x
  have hlogt : Real.log t = L / 8 := by
    rw [Real.log_rpow hx0]
    ring
  have hL2 : 2 ≤ L := by
    have : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  -- Main term: `log (y - 1) ≥ log t = L / 8`.
  have hmain : B * K * x / Real.log ((y : ℝ) - 1) ^ 2 ≤ 64 * B * K * x / L ^ 2 := by
    have hlog1 : L / 8 ≤ Real.log ((y : ℝ) - 1) := hlogt ▸ Real.log_le_log ht0 (by nlinarith)
    calc B * K * x / Real.log ((y : ℝ) - 1) ^ 2 ≤ B * K * x / (L / 8) ^ 2 := by
          gcongr
      _ = 64 * B * K * x / L ^ 2 := by field_simp; ring
  have hsmall := sq_mul_one_add_two_mul_log_pow_add_le hx0 hyu hL2 hlog
  calc _ ≤ 64 * B * K * x / L ^ 2 + x / L ^ 2 := by linarith
    _ ≤ 64 * B * K * x / L ^ 2 + K * x / L ^ 2 := by
        gcongr
        exact le_mul_of_one_le_left hx0.le hK
    _ = (64 * B + 1) * K * x / L ^ 2 := by ring

/-- **Selberg's upper bound for prime pairs.** There is an absolute constant `C` such that for
every nonzero integer `c` and every real `x ≥ 0`, the number of `n ≤ x` such that `n` and `|n - c|`
are both prime is at most `C 𝔖(c) x / (log x)²`, where
`𝔖(c) = ∏_{p ∣ c, p ≠ 2} (p - 1) / (p - 2)`. For `x ≤ 1` there is no such `n`. -/
theorem exists_card_filter_prime_and_prime_sub_le_mul_div_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ≠ 0 → ∀ x : ℝ, 0 ≤ x →
      (#{n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} : ℝ) ≤
        C * (∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)) * x /
          Real.log x ^ 2 := by
  obtain ⟨B, hB, hlevel⟩ := exists_card_filter_prime_and_prime_sub_le_div_log_sq_add
  -- Beyond `x₀`, `log x ≤ x^(1/14) / 2`.
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ 1 / 2 * x ^ (1 / 14 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 14)).bound
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1] with x h hx
    rwa [Real.norm_of_nonneg (Real.log_nonneg hx),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 hev
  set x₀ := max x₁ 256
  refine ⟨64 * B + 1 + Real.log x₀ ^ 2, by positivity, fun c hc x hx ↦ ?_⟩
  set K := ∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)
  have hK := one_le_prod_primeFactors_sub_one_div_sub_two c
  rcases le_or_gt x 1 with hx1 | hx1
  · -- For `x ≤ 1` there are no primes up to `x`.
    have hempty : {n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} = ∅ := by
      refine filter_eq_empty_iff.2 fun n hn hp ↦ ?_
      have : (n : ℝ) ≤ 1 := ((Nat.le_floor_iff hx).1 (mem_Ioc.1 hn).2).trans hx1
      have := hp.1.two_le
      have : n ≤ 1 := by exact_mod_cast ‹(n : ℝ) ≤ 1›
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hx) (sq_nonneg _)
  have hlog : 0 < Real.log x := Real.log_pos hx1
  rcases le_or_gt x₀ x with hx₀ | hx₀
  · -- Large `x`: sieve at the level `⌊x^(1/4)⌋`.
    obtain ⟨hy3, hbound⟩ := level_bound_le hB hK ((le_max_right _ _).trans hx₀)
      (hx₁ x ((le_max_left _ _).trans hx₀))
    refine (hlevel c hc x (by linarith) _ hy3).trans (hbound.trans ?_)
    have hC : 64 * B + 1 ≤ 64 * B + 1 + Real.log x₀ ^ 2 := by linarith [sq_nonneg (Real.log x₀)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by linarith)) (by linarith)) (sq_nonneg _)
  · -- Small `x`: the trivial bound `x`, since `log² x ≤ log² x₀`.
    have hcard : (#{n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} : ℝ) ≤ x := by
      calc (#{n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} : ℝ)
          ≤ #(Ioc 0 ⌊x⌋₊) := by exact_mod_cast card_filter_le _ _
        _ = ⌊x⌋₊ := by rw [Nat.card_Ioc, Nat.sub_zero]
        _ ≤ x := Nat.floor_le (by linarith)
    have hlog₀ : Real.log x ^ 2 ≤ Real.log x₀ ^ 2 :=
      pow_le_pow_left₀ hlog.le (Real.log_le_log (by linarith) hx₀.le) 2
    refine hcard.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc x * Real.log x ^ 2 ≤ x * (Real.log x₀ ^ 2 * K) :=
          mul_le_mul_of_nonneg_left (hlog₀.trans (le_mul_of_one_le_right (sq_nonneg _) hK))
            (by linarith)
      _ ≤ x * ((64 * B + 1 + Real.log x₀ ^ 2) * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
            (by linarith)
      _ = (64 * B + 1 + Real.log x₀ ^ 2) * K * x := by ring

/-- An `n ∈ (0, N]` with `n` and `|n - (-h)|` prime is a prime `n ≤ N` with `n + h` prime: the
prime pairs with shift `h` are those counted with `c = -h`. -/
private theorem mem_filter_Ioc_prime_and_prime_sub_neg_iff {N h n : ℕ} :
    n ∈ {n ∈ Ioc 0 N | n.Prime ∧ (((n : ℕ) : ℤ) - -(h : ℤ)).natAbs.Prime} ↔
      (n.Prime ∧ (n + h).Prime) ∧ n ≤ N := by
  rw [mem_filter, mem_Ioc, sub_neg_eq_add, ← Nat.cast_add, Int.natAbs_natCast]
  constructor
  · rintro ⟨⟨-, hn⟩, hp, hph⟩
    exact ⟨⟨hp, hph⟩, hn⟩
  · rintro ⟨⟨hp, hph⟩, hn⟩
    exact ⟨⟨hp.pos, hn⟩, hp, hph⟩

/-- **Selberg's upper bound for twin primes.** There is an absolute constant `C` such that for
every real `x ≥ 0`, the number of primes `p ≤ x` with `p + 2` prime is at most
`C x / (log x)²`. -/
theorem exists_card_filter_primesLE_prime_add_two_le_mul_div_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (#{p ∈ Nat.primesLE ⌊x⌋₊ | (p + 2).Prime} : ℝ) ≤ C * x / Real.log x ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_card_filter_prime_and_prime_sub_le_mul_div_log_sq
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hK : ∏ p ∈ (-((2 : ℕ) : ℤ)).natAbs.primeFactors with p ≠ 2,
      ((p : ℝ) - 1) / (p - 2) = 1 := by
    have h2 : ({2} : Finset ℕ).filter (· ≠ 2) = ∅ := by decide
    rw [show (-((2 : ℕ) : ℤ)).natAbs = 2 by rfl, Nat.prime_two.primeFactors, h2, prod_empty]
  have hset : {p ∈ Nat.primesLE ⌊x⌋₊ | (p + 2).Prime} =
      {n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - -((2 : ℕ) : ℤ)).natAbs.Prime} := by
    ext n
    rw [mem_filter_Ioc_prime_and_prime_sub_neg_iff, mem_filter, Nat.mem_primesLE]
    tauto
  have := h (-((2 : ℕ) : ℤ)) (by norm_num) x hx
  rwa [hK, mul_one, ← hset] at this

/-- **Selberg's upper bound for Goldbach representations.** There is an absolute constant `C`
such that for every natural number `N`, the number of primes `p ≤ N` with `N - p` prime is at
most `C 𝔖(N) N / (log N)²`, where `𝔖(N) = ∏_{p ∣ N, p ≠ 2} (p - 1) / (p - 2)`. -/
theorem exists_card_filter_primesLE_prime_sub_le_mul_div_log_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (#{p ∈ Nat.primesLE N | (N - p).Prime} : ℝ) ≤
        C * (∏ p ∈ N.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)) * N /
          Real.log N ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_card_filter_prime_and_prime_sub_le_mul_div_log_sq
  refine ⟨C, hC, fun N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hsub : {p ∈ Nat.primesLE N | (N - p).Prime} ⊆
      {n ∈ Ioc 0 ⌊(N : ℝ)⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - (N : ℤ)).natAbs.Prime} := by
    intro p hp
    obtain ⟨hpN, hNp⟩ := mem_filter.1 hp
    obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.1 hpN
    rw [Nat.floor_natCast]
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨hp.pos, hpN⟩, hp, ?_⟩
    rwa [Int.natAbs_natCast_sub_natCast_of_le hpN]
  have := h N (by exact_mod_cast hN.ne') N (Nat.cast_nonneg N)
  rw [Int.natAbs_natCast] at this
  refine le_trans ?_ this
  exact_mod_cast card_le_card hsub

/-- For `h ≠ 0`, the primes `p ≤ x` such that `p + h` is also prime number `O(x / (log x)²)`. -/
theorem isBigO_ncard_prime_and_prime_add {h : ℕ} (hh : h ≠ 0) :
    (fun x : ℝ ↦ ({p : ℕ | (p.Prime ∧ (p + h).Prime) ∧ (p : ℝ) ≤ x}.ncard : ℝ)) =O[atTop]
      fun x ↦ x / Real.log x ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_card_filter_prime_and_prime_sub_le_mul_div_log_sq
  refine .of_bound
    (C * ∏ p ∈ (-(h : ℤ)).natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  -- The pairs up to `x` are those counted by the bound with the shift `c = -h`.
  have hset : {n : ℕ | (n.Prime ∧ (n + h).Prime) ∧ (n : ℝ) ≤ x} =
      ↑({n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - -(h : ℤ)).natAbs.Prime}) := by
    ext n
    rw [Finset.mem_coe, mem_filter_Ioc_prime_and_prime_sub_neg_iff,
      Nat.le_floor_iff (by linarith)]
    rfl
  rw [hset, Set.ncard_coe_finset, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity))]
  refine (hC (-(h : ℤ)) (by simpa using hh) x (by linarith)).trans_eq ?_
  ring

/-- **Brun's theorem for prime pairs.** For every `h ≠ 0`, the sum of `1 / p` over the primes `p`
such that `p + h` is also prime converges. -/
theorem summable_one_div_prime_and_prime_add {h : ℕ} (hh : h ≠ 0) :
    Summable fun p : {p : ℕ | p.Prime ∧ (p + h).Prime} ↦ (1 : ℝ) / p :=
  Set.summable_one_div_of_ncard_isBigO _ one_lt_two <| by
    simpa only [Real.rpow_two, Set.mem_ofPred_eq] using isBigO_ncard_prime_and_prime_add hh

/-- For every `h ≠ 0`, the sum of `1 / (p + h)` over the primes `p` such that `p + h` is also
prime converges. -/
theorem summable_one_div_add_prime_and_prime_add {h : ℕ} (hh : h ≠ 0) :
    Summable fun p : {p : ℕ | p.Prime ∧ (p + h).Prime} ↦ (1 : ℝ) / (p + h) :=
  (summable_one_div_prime_and_prime_add hh).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦
    one_div_le_one_div_of_le (by exact_mod_cast p.property.1.pos) (by simp)

/-- For every `h ≠ 0`, the sum of `1 / p + 1 / (p + h)` over the prime pairs `p, p + h`
converges. -/
theorem summable_one_div_add_one_div_add_prime_and_prime_add {h : ℕ} (hh : h ≠ 0) :
    Summable fun p : {p : ℕ | p.Prime ∧ (p + h).Prime} ↦ (1 : ℝ) / p + 1 / (p + h) :=
  (summable_one_div_prime_and_prime_add hh).add (summable_one_div_add_prime_and_prime_add hh)

/-- **Brun's theorem**, first sum: the sum of `1 / p` over the twin primes `p, p + 2`
converges. -/
theorem summable_one_div_prime_and_prime_add_two :
    Summable fun p : {p : ℕ | p.Prime ∧ (p + 2).Prime} ↦ (1 : ℝ) / p :=
  summable_one_div_prime_and_prime_add two_ne_zero

/-- **Brun's theorem**, second sum: the sum of `1 / (p + 2)` over the twin primes `p, p + 2`
converges. -/
theorem summable_one_div_add_two_prime_and_prime_add_two :
    Summable fun p : {p : ℕ | p.Prime ∧ (p + 2).Prime} ↦ (1 : ℝ) / (p + 2) := by
  simpa using summable_one_div_add_prime_and_prime_add two_ne_zero

/-- **Brun's theorem.** The sum of `1 / p + 1 / (p + 2)` over the twin prime pairs `p, p + 2`
converges. -/
theorem summable_one_div_add_one_div_add_two_prime_and_prime_add_two :
    Summable fun p : {p : ℕ | p.Prime ∧ (p + 2).Prime} ↦ (1 : ℝ) / p + 1 / (p + 2) :=
  summable_one_div_prime_and_prime_add_two.add summable_one_div_add_two_prime_and_prime_add_two

end TauCeti
