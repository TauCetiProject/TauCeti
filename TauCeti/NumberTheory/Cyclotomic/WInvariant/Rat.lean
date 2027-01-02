/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
import TauCeti.NumberTheory.Bernoulli.PadicIntegral
import TauCeti.NumberTheory.Cyclotomic.WInvariant.DyadicPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
import TauCeti.NumberTheory.Padics.PadicVal.Int

/-!
# The numbers `w_i(ℚ)`

This file computes the order `w_i(ℚ)` of the group `W_i(ℚ) = H⁰(ℚ, ℚ/ℤ(i))` for `i ≠ 0`. It is `2`
for odd `i`, and for even `i` it is

`w_i(ℚ) = 2 ^ (2 + v₂(i)) * ∏ ℓ ^ (1 + v_ℓ(i))`,

where the product runs over the odd primes `ℓ` such that `ℓ - 1` divides `i`. For example
`w_2(ℚ) = 24`, `w_4(ℚ) = 240` and `w_6(ℚ) = 504`. The group `W_0(ℚ)` is infinite. The roots of
unity are taken in any normal extension `K` of `ℚ` that contains all of them, for instance an
algebraic closure or the maximal abelian extension of `ℚ`.

For `k ≥ 1`, the number `w_{2k}(ℚ)` is the denominator of `B_{2k} / 4k`, where `B_{2k}` is the
Bernoulli number. Both have the same exponent at every prime `p`: it is `1 + v_p(4k)` if `p - 1`
divides `2k`, and `0` otherwise. For the denominator this uses the theorem of von Staudt and Clausen
if `p - 1` divides `2k`, and the `p`-integrality of `B_{2k} / 2k` otherwise.

The group `W_i(ℚ)` is the target of the `e`-invariant on the torsion of `K_{2i-1}(ℤ)`.

## Main results

* `TauCeti.wInvariant_rat_of_odd`: `w_i(ℚ) = 2` for odd `i`.
* `TauCeti.wInvariant_rat_of_even`: the product formula for `w_i(ℚ)` for even `i ≠ 0`.
* `TauCeti.wInvariant_rat_two`: `w_2(ℚ) = 24`.
* `TauCeti.factorization_wInvariant_rat_of_even`: the exponent of a prime in `w_i(ℚ)`, for even
  `i ≠ 0`.
* `TauCeti.wInvariant_rat_two_mul`: `w_{2k}(ℚ)` is the denominator of `B_{2k} / 4k`, for `k ≠ 0`.
* `TauCeti.prime_dvd_wInvariant_rat_iff`: a prime `p` divides `w_i(ℚ)` exactly when `p - 1`
  divides `i`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Example 2.1.2 and Lemma 2.4.
-/

public section

namespace TauCeti

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [∀ n : ℕ+, HasEnoughRootsOfUnity K n]
  {i : ℤ}

/-- **`w_i(ℚ) = 2` for odd `i`.** -/
theorem wInvariant_rat_of_odd (hi : Odd i) : wInvariant ℚ K i = 2 := by
  have (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity K n :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨n, NeZero.pos n⟩
  rw [wInvariant_eq_prod_primary_mul_prod_of_coprime_discr (S := {2}) (by simp [Nat.prime_two])
    (by simp) (by simp), Finset.prod_singleton,
    WInvariant.natCard_primary_two_rat K (by rintro rfl; simp at hi), ite_eq_left hi,
    Finset.filter_eq_empty_iff.2, Finset.prod_empty, mul_one]
  -- For an odd prime `ℓ`, the even number `ℓ - 1` does not divide `i`.
  rintro ℓ - ⟨hp, h2, h⟩
  exact Int.not_even_iff_odd.2 hi
    (((Int.even_natCast _).2 (hp.even_sub_one (by simpa using h2))).trans_dvd h)

/-- **The numbers `w_i(ℚ)` for even `i ≠ 0`.** The number `w_i(ℚ)` is the product of
`2 ^ (2 + v₂(i))` and of the powers `ℓ ^ (1 + v_ℓ(i))` for the odd primes `ℓ` such that `ℓ - 1`
divides `i`. These primes satisfy `ℓ ≤ |i| + 1`. -/
theorem wInvariant_rat_of_even (hi : i ≠ 0) (h2 : Even i) :
    wInvariant ℚ K i = 2 ^ (2 + padicValInt 2 i) *
      ∏ ℓ ∈ Finset.range (i.natAbs + 2) with ℓ.Prime ∧ ℓ ≠ 2 ∧ ((ℓ - 1 : ℕ) : ℤ) ∣ i,
        ℓ ^ (1 + padicValInt ℓ i) := by
  have (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity K n :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨n, NeZero.pos n⟩
  simp only [wInvariant_eq_prod_primary_mul_prod_of_coprime_discr (F := ℚ) (S := {2})
    (by simp [Nat.prime_two]) (by simp) (by simp), Finset.prod_singleton, Finset.mem_singleton,
    WInvariant.natCard_primary_two_rat K hi, ite_eq_right (Int.not_odd_iff_even.2 h2)]

/-- **`w_2(ℚ) = 24 = 2 ^ 3 * 3`.** -/
theorem wInvariant_rat_two : wInvariant ℚ K 2 = 24 := by
  rw [wInvariant_rat_of_even K two_ne_zero even_two, show Finset.filter _ _ = {3} by decide,
    Finset.prod_singleton,
    padicValInt_eq_of_dvd_of_not_dvd (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 3) (v := 0) (by norm_num) (by norm_num)]
  norm_num

/-- **The exponent of a prime in `w_i(ℚ)`, for even `i ≠ 0`.** It is `1 + v_p(2i)` if `p - 1`
divides `i`, and `0` otherwise. The factor `2` in `2i` only matters for `p = 2`. -/
theorem factorization_wInvariant_rat_of_even (hi : i ≠ 0) (h2 : Even i) {p : ℕ} (hp : p.Prime) :
    (wInvariant ℚ K i).factorization p =
      if ((p - 1 : ℕ) : ℤ) ∣ i then 1 + padicValInt p (2 * i) else 0 := by
  have (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity K n :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨n, NeZero.pos n⟩
  have := Fact.mk hp
  have := WInvariant.finite_of_numberField ℚ K hi
  refine Nat.pow_right_injective hp.two_le ?_
  beta_reduce
  rw [← WInvariant.natCard_primary _ _ _ hp, padicValInt.mul two_ne_zero hi]
  obtain rfl | hp2 := eq_or_ne p 2
  · rw [WInvariant.natCard_primary_two_rat K hi, ite_eq_right (Int.not_odd_iff_even.2 h2),
      show padicValInt 2 2 = 1 from padicValInt_self]
    simp [← add_assoc]
  · have : padicValInt p 2 = 0 := padicValInt.eq_zero_of_not_dvd
      (by exact_mod_cast fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h))
    rw [WInvariant.natCard_primary_rat K hp2 hi, this, zero_add, apply_ite (p ^ ·), pow_zero]

/-- **`w_{2k}(ℚ)` is the denominator of `B_{2k} / 4k`** in lowest terms, for `k ≠ 0`. -/
theorem wInvariant_rat_two_mul {k : ℕ} (hk : k ≠ 0) :
    wInvariant ℚ K (2 * k) = (bernoulli (2 * k) / (4 * k)).den := by
  have hk' : (2 * k : ℤ) ≠ 0 := by simpa using hk
  have := WInvariant.finite_of_numberField ℚ K hk'
  refine Nat.eq_of_factorization_eq ?_ (Rat.den_ne_zero _) fun p ↦ ?_
  · rw [wInvariant_def]
    exact Nat.card_pos.ne'
  by_cases hp : p.Prime
  · have := Fact.mk hp
    rw [factorization_wInvariant_rat_of_even K hk' (even_two_mul _) hp,
      factorization_den_bernoulli_two_mul_div_four_mul hk, ← Nat.multiplicity_eq_factorization hp,
      show (2 * (2 * k) : ℤ) = (4 * k : ℕ) by push_cast; ring]
    norm_cast
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **The prime divisors of `w_i(ℚ)`.** A prime `p` divides `w_i(ℚ)` exactly when `p - 1` divides
`i`. This holds for every integer `i`; for odd `i` only `p = 2` qualifies, and `w_0(ℚ) = 0`. -/
theorem prime_dvd_wInvariant_rat_iff {p : ℕ} (hp : p.Prime) :
    p ∣ wInvariant ℚ K i ↔ ((p - 1 : ℕ) : ℤ) ∣ i := by
  have := Fact.mk hp
  have : HasEnoughRootsOfUnity K p := ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨p, hp.pos⟩
  exact WInvariant.dvd_wInvariant_iff_of_coprime_discr (by simp)

end TauCeti
