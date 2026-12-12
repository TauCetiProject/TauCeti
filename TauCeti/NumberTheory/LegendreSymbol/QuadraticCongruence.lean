/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic

/-!
# Solutions of the congruences `x² + 1 ≡ 0`, `x² - x + 1 ≡ 0` and `x² - x + c ≡ 0`

For an odd prime `p` and an integer `a` prime to `p`, reduction modulo `p` is a bijection from the
square roots of `a` modulo `p ^ k` (`k ≥ 1`) to those modulo `p`, by Hensel's lemma
`ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots`. So their number is `1 + (a | p)` at every
level `p ^ k`.

Combined with the Chinese remainder theorem this counts the solutions of `x² + 1 ≡ 0 (mod N)` and
of `x² - x + 1 ≡ 0 (mod N)`. Away from `2`, the first congruence asks for a square root of `-1`;
completing the square, `4 (x² - x + 1) = (2 x - 1)² + 3`, the second asks away from `2` for a
square root of `-3`, and `(-3 | p) = (p | 3)`. The primes `2` and `3`, where the discriminants
`-4` and `-3` are not prime to `p`, are computed directly: `x² + 1 ≡ 0` has one solution modulo
`2` and none modulo `4`, and `x² - x + 1 ≡ 0` has none modulo `2`, one modulo `3` and none modulo
`9`. The resulting counts are

* `#{x mod N | x² + 1 = 0} = 0` if `4 ∣ N`, and `∏_{p ∣ N} (1 + χ₄(p))` otherwise;
* `#{x mod N | x² - x + 1 = 0} = 0` if `9 ∣ N`, and `∏_{p ∣ N} (1 + (p | 3))` otherwise,

where `χ₄` is the character of `ℤ/4ℤ`, so that `χ₄(p) = (-1 | p)` for odd `p` and `χ₄(2) = 0`.
They hold also for `N = 0`, as neither polynomial has an integer root. These are the numbers of
elliptic points of order two and three of `Γ₀(N)`.

For a prime `d ≡ 3 (mod 4)` and a prime `p` inert in `ℚ(√-d)`, that is `(p | d) = -1`, the
polynomial `x² - x + (d + 1) / 4` of `(1 + √-d) / 2` has no root modulo `p`. So it stays
irreducible over `𝔽_p`, and the reduction of `(1 + √-d) / 2` at `p` generates the residue field
`𝔽_{p²}`, on which the Frobenius acts as complex conjugation.

## Main results

* `TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one`: the count `1 + (a | p)` of
  square roots of a unit `a` modulo `p ^ k`.
* `TauCeti.ZMod.natCard_sq_add_one_eq_zero`: the number of roots of `x² + 1` modulo `N`.
* `TauCeti.ZMod.natCard_sq_sub_self_add_one_eq_zero`: the number of roots of `x² - x + 1` modulo
  `N`.
* `TauCeti.exists_prime_dvd_legendreSym_eq_neg_one`: if `(n | d) = -1` for a prime `d`, then
  `(ℓ | d) = -1` for some prime factor `ℓ` of `n`.
* `TauCeti.not_dvd_sq_sub_self_add_of_legendreSym_eq_neg_one`: for a prime `d ≡ 3 (mod 4)` and a
  natural number `p` with `(p | d) = -1`, the polynomial `x² - x + (d + 1) / 4` of
  `(1 + √-d) / 2` has no root modulo `p`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Corollary 3.7.2.
* `TauCeti.not_dvd_sq_sub_self_add_of_legendreSym_eq_neg_one` is adapted from Tau Ceti PR #53827
  by ajirving, following `New.mem_normPairClosure_of_pow_eq` in
  `Lib.General.NumberTheory.PadicLimitsValuation` of https://github.com/lsernau/grh-lean (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Proposition 1.43.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 4, §2.
-/

public section

namespace TauCeti.ZMod

variable {p : ℕ} [Fact p.Prime]

/-! ### Square roots modulo odd prime powers -/

/-- **Square roots modulo odd prime powers.** For an odd prime `p`, an integer `a` prime to `p`
and `k ≠ 0`, the number of square roots of `a` modulo `p ^ k` is `1 + (a | p)`. -/
theorem natCard_sqrts_prime_pow_eq_legendreSym_add_one (hp : p ≠ 2) {k : ℕ} (hk : k ≠ 0) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    (Nat.card {x : ZMod (p ^ k) // x ^ 2 = a} : ℤ) = legendreSym p a + 1 := by
  rw [ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots
      ((Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm hp)) hk ha,
    ← _root_.legendreSym.card_sqrts p hp a, ← Nat.card_eq_card_toFinset, Set.coe_ofPred]

/-! ### The congruence `x² + 1 ≡ 0` -/

/-- Modulo an odd prime power `p ^ k`, `k ≠ 0`, the polynomial `x² + 1` has `1 + χ₄(p)` roots. -/
theorem natCard_sq_add_one_eq_zero_prime_pow (hp : p ≠ 2) {k : ℕ} (hk : k ≠ 0) :
    (Nat.card {x : ZMod (p ^ k) // x ^ 2 + 1 = 0} : ℤ) = 1 + ZMod.χ₄ p := by
  have hneg : Nat.card {x : ZMod (p ^ k) // x ^ 2 + 1 = 0} =
      Nat.card {x : ZMod (p ^ k) // x ^ 2 = ((-1 : ℤ) : ZMod (p ^ k))} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by push_cast; exact add_eq_zero_iff_eq_neg)
  rw [hneg, natCard_sqrts_prime_pow_eq_legendreSym_add_one hp hk
    (by push_cast; exact neg_ne_zero.mpr one_ne_zero), _root_.legendreSym.at_neg_one hp, add_comm]

/-- **Square roots of `-1` modulo `N`.** The polynomial `x² + 1` has no roots modulo `N` if
`4 ∣ N`, and otherwise `∏_{p ∣ N} (1 + χ₄(p))` roots, where `χ₄(p) = (-1 | p)` for odd `p` and
`χ₄(2) = 0`. -/
theorem natCard_sq_add_one_eq_zero (N : ℕ) :
    (Nat.card {x : ZMod N // x ^ 2 + 1 = 0} : ℤ) =
      if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p) := by
  have h4' : ∀ y : ZMod 4, y ^ 2 + 1 ≠ 0 := by decide
  rcases eq_or_ne N 0 with rfl | hN
  · have : IsEmpty {x : ZMod 0 // x ^ 2 + 1 = 0} :=
      ⟨fun ⟨x, hx⟩ ↦ (fun y : ℤ ↦ by positivity : ∀ y : ℤ, y ^ 2 + 1 ≠ 0) x hx⟩
    simp [Nat.card_of_isEmpty]
  have hcrt := ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors hN (.X ^ 2 + 1)
  simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at hcrt
  have hfour : 4 = 2 ^ 2 := by norm_num
  have h4 : 4 ∣ N ↔ 2 ≤ N.factorization 2 := by
    rw [hfour]
    exact Nat.prime_two.pow_dvd_iff_le_factorization hN
  split_ifs with hN4
  · -- A root modulo `N` would reduce to a root modulo `4`.
    have h0 := ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd (P := .X ^ 2 + 1) (m := 4)
      hN4 (by simpa using h4')
    simp only [map_add, map_pow, Polynomial.aeval_X, map_one] at h0
    rw [h0, Nat.cast_zero]
  · rw [hcrt, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hk : N.factorization p ≠ 0 :=
      (hpp.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)).ne'
    rcases eq_or_ne p 2 with rfl | hp2
    · have htwoExponent : N.factorization 2 = 1 := by omega
      rw [htwoExponent, pow_one, Nat.card_eq_fintype_card]
      decide
    · exact natCard_sq_add_one_eq_zero_prime_pow hp2 hk

/-! ### The congruence `x² - x + 1 ≡ 0` -/

/-- Modulo a power `p ^ k`, `k ≠ 0`, of a prime `p ≠ 3`, the polynomial `x² - x + 1` has
`1 + (p | 3)` roots. At `p = 2` there are none, as `(2 | 3) = -1`. -/
theorem natCard_sq_sub_self_add_one_eq_zero_prime_pow (hp3 : p ≠ 3) {k : ℕ}
    (hk : k ≠ 0) :
    (Nat.card {x : ZMod (p ^ k) // x ^ 2 - x + 1 = 0} : ℤ) = 1 + legendreSym 3 p := by
  -- Modulo `2`, and hence modulo `2 ^ k`, the polynomial `x² - x + 1` has no roots.
  rcases eq_or_ne p 2 with rfl | hp2
  · have h0 := ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd (P := .X ^ 2 - .X + 1) (m := 2)
      (dvd_pow_self 2 hk) (by simp)
    simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_one] at h0
    rw [h0, Nat.cast_zero, Nat.cast_ofNat, _root_.legendreSym.at_two (p := 3) (by norm_num)]
    decide
  have h2 : IsUnit (2 : ZMod (p ^ k)) := by
    rw [ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k hk, map_ofNat]
    exact Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  -- Completing the square: `x ↦ 2 x - 1` carries the roots of `x² - x + 1` to the square roots
  -- of `-3`, since `(2 x - 1)² + 3 = 4 (x² - x + 1)`.
  have hsq : Nat.card {x : ZMod (p ^ k) // x ^ 2 - x + 1 = 0} =
      Nat.card {y : ZMod (p ^ k) // y ^ 2 = ((-3 : ℤ) : ZMod (p ^ k))} := by
    refine Nat.card_congr (((Units.mulLeft h2.unit).trans (Equiv.subRight 1)).subtypeEquiv
      fun x ↦ ?_)
    simp only [Equiv.trans_apply, Units.mulLeft_apply, IsUnit.unit_spec, Equiv.subRight_apply]
    push_cast
    refine ⟨fun h ↦ by linear_combination 4 * h, fun h ↦ ?_⟩
    exact ((h2.mul h2).mul_right_eq_zero).mp (by linear_combination h)
  have ha : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_neg]
    exact_mod_cast fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h)
  -- `(-3 | p) = (p | 3)` is quadratic reciprocity for the odd prime discriminant `3* = -3`.
  have h3 : legendreSym p (-3) = legendreSym 3 p := by
    simpa using Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym (p := 3) (q := p)
      (by norm_num) hp2
  rw [hsq, natCard_sqrts_prime_pow_eq_legendreSym_add_one hp2 hk ha, h3, add_comm]

/-- **Roots of `x² - x + 1` modulo `N`.** The polynomial `x² - x + 1` has no roots modulo
`N` if `9 ∣ N`, and otherwise `∏_{p ∣ N} (1 + (p | 3))` roots. The factor `1 + (p | 3)` is `0` at
`p = 2`, `1` at `p = 3`, and `1 + (-3 | p)` at every other prime. -/
theorem natCard_sq_sub_self_add_one_eq_zero (N : ℕ) :
    (Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} : ℤ) =
      if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p) := by
  have h9 : ∀ y : ZMod 9, y ^ 2 - y + 1 ≠ 0 := by decide
  rcases eq_or_ne N 0 with rfl | hN
  · have : IsEmpty {x : ZMod 0 // x ^ 2 - x + 1 = 0} :=
      ⟨fun ⟨x, hx⟩ ↦ (fun y : ℤ ↦ by nlinarith [sq_nonneg (2 * y - 1)] :
        ∀ y : ℤ, y ^ 2 - y + 1 ≠ 0) x hx⟩
    simp [Nat.card_of_isEmpty]
  have hcrt := ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors hN (.X ^ 2 - .X + 1)
  simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_one] at hcrt
  have hnine : 9 = 3 ^ 2 := by norm_num
  have h9N : 9 ∣ N ↔ 2 ≤ N.factorization 3 := by
    rw [hnine]
    exact Nat.prime_three.pow_dvd_iff_le_factorization hN
  split_ifs with hN9
  · -- A root modulo `N` would reduce to a root modulo `9`.
    have h0 := ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd (P := .X ^ 2 - .X + 1) (m := 9)
      hN9 (by simpa using h9)
    simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_one] at h0
    rw [h0, Nat.cast_zero]
  · rw [hcrt, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hk : N.factorization p ≠ 0 :=
      (hpp.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)).ne'
    rcases eq_or_ne p 3 with rfl | hp3
    · have hthreeExponent : N.factorization 3 = 1 := by omega
      rw [hthreeExponent, pow_one, Nat.card_eq_fintype_card]
      decide
    · exact natCard_sq_sub_self_add_one_eq_zero_prime_pow hp3 hk

end TauCeti.ZMod

namespace TauCeti

/-! ### Prime factors with Legendre symbol `-1` -/

/-- If `(n | d) = -1` for a prime `d`, then `(ℓ | d) = -1` for some prime factor `ℓ` of `n`, by
multiplicativity. -/
theorem exists_prime_dvd_legendreSym_eq_neg_one {d n : ℕ} [Fact d.Prime]
    (h : legendreSym d n = -1) : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ n ∧ legendreSym d ℓ = -1 := by
  induction n using Nat.recOnMul with
  | zero => simp [legendreSym.at_zero] at h
  | one => simp [legendreSym.at_one] at h
  | prime ℓ hℓ => exact ⟨ℓ, hℓ, dvd_rfl, h⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul, legendreSym.mul] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h with ⟨-, hb'⟩ | ⟨ha', -⟩
    · obtain ⟨ℓ, hℓ, hℓb, hℓd⟩ := hb hb'
      exact ⟨ℓ, hℓ, dvd_mul_of_dvd_right hℓb a, hℓd⟩
    · obtain ⟨ℓ, hℓ, hℓa, hℓd⟩ := ha ha'
      exact ⟨ℓ, hℓ, dvd_mul_of_dvd_left hℓa b, hℓd⟩

/-! ### Roots of `x² - x + (d + 1) / 4` at an inert prime -/

/-- The case of `not_dvd_sq_sub_self_add_of_legendreSym_eq_neg_one` where `p` is prime. -/
private theorem not_dvd_sq_sub_self_add_of_legendreSym_eq_neg_one_of_prime {d p : ℕ}
    [Fact d.Prime] [Fact p.Prime] (hd : d % 4 = 3) (h : legendreSym d p = -1) (m : ℤ) :
    ¬ (p : ℤ) ∣ m ^ 2 - m + ((d + 1) / 4 : ℕ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, d + 1 = 4 * c := ⟨(d + 1) / 4, by omega⟩
  have hc_div : (d + 1) / 4 = c := by omega
  rw [hc_div]
  have hd2 : d ≠ 2 := by omega
  rcases eq_or_ne p 2 with rfl | hp2
  · -- `(2 | d) = -1` forces `d ≡ 3 (mod 8)`, so `c` is odd while `m² - m` is even.
    rw [Nat.cast_ofNat, legendreSym.at_two hd2, ZMod.χ₈_nat_eq_if_mod_eight] at h
    have hc2 : ¬ Even c := by
      rw [Nat.not_even_iff_odd, Nat.odd_iff]
      split_ifs at h
      omega
    rw [Nat.cast_ofNat, ← even_iff_two_dvd]
    simp [Int.even_add, Int.even_sub, Int.even_pow, hc2]
  · -- For odd `p`, `4 (m² - m + c) = (2m - 1)² + d` would make `-d` a square modulo `p`,
    -- while `(-d | p) = (p | d) = -1` by quadratic reciprocity.
    intro hdvd
    have key := Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym hd2 hp2
    rw [h, Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hd,
      legendreSym.eq_neg_one_iff] at key
    refine key ⟨2 * m - 1, ?_⟩
    have hN : ((m ^ 2 - m + c : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have hc' : ((d : ℤ) : ZMod p) + 1 = 4 * c := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod p)) hc
    push_cast at hN hc' ⊢
    linear_combination (-4) * hN - hc'

/-- **An inert modulus has no root of the minimal polynomial of `(1 + √-d) / 2`.** If
`d ≡ 3 (mod 4)` is prime and `(p | d) = -1`, as for a prime `p` inert in `ℚ(√-d)`, then
`x² - x + (d + 1) / 4` has no root modulo `p`. -/
theorem not_dvd_sq_sub_self_add_of_legendreSym_eq_neg_one {d p : ℕ} [Fact d.Prime]
    (hd : d % 4 = 3) (h : legendreSym d p = -1) (m : ℤ) :
    ¬ (p : ℤ) ∣ m ^ 2 - m + ((d + 1) / 4 : ℕ) := by
  obtain ⟨ℓ, hℓ, hℓp, hℓd⟩ := exists_prime_dvd_legendreSym_eq_neg_one h
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact fun hdvd ↦ not_dvd_sq_sub_self_add_of_legendreSym_eq_neg_one_of_prime hd hℓd m
    ((Int.natCast_dvd_natCast.mpr hℓp).trans hdvd)

end TauCeti
