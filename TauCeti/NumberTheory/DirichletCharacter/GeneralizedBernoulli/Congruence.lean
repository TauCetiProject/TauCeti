/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.Bernoulli.Polynomials

/-!
# Generalized Bernoulli numbers at an odd modulus, modulo the modulus

Let `χ` be a Dirichlet character modulo an odd number `N` with values in a ring `A`, read in a
`ℚ`-algebra `R` through `A → R`, and let `red : A → F` be a ring homomorphism to a ring of
characteristic `N`. The generalized Bernoulli number `Bₙ,χ = Nⁿ⁻¹ ∑ₐ χ(a) Bₙ(ã / N)` has at most
simple poles at the primes dividing `N`, and its residue is a character sum:

`N Bₙ,χ ≡ ∑ₐ χ(a) aⁿ  (mod N)`.

Indeed `Nⁿ Bₙ(x / N) = ∑ᵢ (n choose i) Bᵢ xⁿ⁻ⁱ Nⁱ`, and by von Staudt–Clausen every term with
`i ≥ 1` is integral at the primes dividing `N` and divisible by `N` (`B₁ = -1/2` needs `N` odd).
Since the denominators of the Bernoulli numbers contain other primes, the congruence is stated
after multiplying by a natural number `D ≡ 1` modulo `N`.

At an odd prime `ℓ`, for a character `ω` lifting reduction modulo `ℓ`, that is `red (ω a) = a`,
such as the Teichmüller character attached to a prime above `ℓ`, the character sum for `χ = ω⁻ⁿ`
counts the nonzero residues, so

`ℓ Bₙ,ω⁻ⁿ ≡ ℓ - 1 ≡ -1  (mod ℓ)`.

In particular `Bₙ,ω⁻ⁿ` is not `ℓ`-integral: its valuation at the prime `ker red` is `-1`. This is
the Kummer–von Staudt input of Ribet's construction of an Eisenstein series of character `ω⁻ⁿ`
congruent to `1`, whose constant term `L(1 - n, ω⁻ⁿ) / 2 = -Bₙ,ω⁻ⁿ / (2n)` therefore has
negative valuation.

## Main results

* `DirichletCharacter.exists_natCast_mul_generalizedBernoulli_eq_and_map_eq`:
  `N Bₙ,χ ≡ ∑ₐ χ(a) aⁿ (mod N)` for odd `N`.
* `DirichletCharacter.odd_of_forall_map_apply_eq_val`: a character lifting reduction modulo `ℓ`
  is odd.
* `DirichletCharacter.exists_natCast_mul_generalizedBernoulli_inv_pow_eq_and_map_eq_neg_one`:
  `ℓ Bₙ,ω⁻ⁿ ≡ -1 (mod ℓ)` for `ω` lifting reduction modulo `ℓ`.
* `DirichletCharacter.map_eq_zero_of_algebraMap_mul_generalizedBernoulli_inv_pow_eq`:
  if `d Bₙ,ω⁻ⁿ` is the image of an element of `A`, then `red d = 0`.

## References

* K. A. Ribet, *Report on mod `ℓ` representations of `Gal(Qbar/Q)`*, Motives (Seattle, 1991),
  Proc. Sympos. Pure Math. 55, Part 2 (1994), proof of Theorem 2.1, Step 2.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Chapter 4 (generalized
  Bernoulli numbers) and Chapter 5 (their congruences).
-/

public section

open Finset

namespace DirichletCharacter

variable {A R F : Type*} [CommRing A] [CommRing R] [Algebra ℚ R] [Algebra A R] [CommRing F]

section OddModulus

variable {N : ℕ} [NeZero N] [CharP F N]

/-- **`N Bₙ,χ` modulo an odd modulus `N`.** For a character `χ` modulo the odd number `N` with
values in `A`, read in the `ℚ`-algebra `R`, there are a natural number `D ≡ 1` modulo `N` and
`z ∈ A` with image `D N Bₙ,χ` in `R`, whose image under every ring homomorphism `red` to a ring of
characteristic `N` is the character sum `∑ₐ red (χ a) aⁿ`. -/
theorem exists_natCast_mul_generalizedBernoulli_eq_and_map_eq (hN : _root_.Odd N)
    (χ : DirichletCharacter A N) (red : A →+* F) (n : ℕ) :
    ∃ D : ℕ, D ≡ 1 [MOD N] ∧ ∃ z : A,
      algebraMap A R z = D * (N * generalizedBernoulli (χ.ringHomComp (algebraMap A R)) n) ∧
        red z = ∑ a : ZMod N, red (χ a) * (a.val : F) ^ n := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨D, hD, h⟩ :=
    TauCeti.exists_coprime_forall_exists_natCast_mul_pow_mul_bernoulli_eval_eq hN n
  choose m hm using h
  -- normalize `D` to `D ^ φ(N) ≡ 1` by the Fermat–Euler theorem
  obtain ⟨t, ht⟩ : ∃ t, N.totient = t + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  let rep : ZMod N → ℕ := fun a ↦ if a = 0 then N else a.val
  let c : ZMod N → ℤ := fun a ↦ (D : ℤ) ^ t * ((D : ℤ) * (rep a : ℤ) ^ n + N * m (rep a))
  have hc (a : ZMod N) : ((D ^ N.totient : ℕ) : ℚ) * N * (N : ℚ) ^ ((n : ℤ) - 1) *
      (Polynomial.bernoulli n).eval ((rep a : ℚ) / N) = c a := by
    have := hm (rep a)
    simp only [Int.cast_natCast] at this
    rw [ht, zpow_sub_one₀ hN0, zpow_natCast]
    push_cast [c]
    rw [← this]
    field_simp
    ring
  refine ⟨D ^ N.totient, Nat.ModEq.pow_totient hD, ∑ a : ZMod N, χ a * (c a : A), ?_, ?_⟩
  · rw [generalizedBernoulli_def, map_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_intCast, ← map_intCast (algebraMap ℚ R), ← hc a, MulChar.ringHomComp_apply]
    simp only [map_mul, map_natCast, rep]
    ring
  · have hD1 : (D : F) ^ (t + 1) = 1 := by
      have := (CharP.natCast_eq_natCast F N).mpr (Nat.ModEq.pow_totient hD)
      rw [ht] at this
      push_cast at this
      exact this
    rw [map_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_intCast]
    congr 1
    have hrep : (rep a : F) = a.val := by
      by_cases ha : a = 0 <;> simp [rep, ha, CharP.cast_eq_zero]
    push_cast [c, CharP.cast_eq_zero, hrep]
    linear_combination (a.val : F) ^ n * hD1

end OddModulus

section PrimeModulus

variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP F ℓ]

/-- **A character lifting reduction modulo an odd prime is odd.** If `ω` is a character modulo the
odd prime `ℓ` with values in a ring without zero divisors and `red (ω a) = a` for a ring
homomorphism `red` to a ring of characteristic `ℓ`, then `ω (-1) = -1`. -/
theorem odd_of_forall_map_apply_eq_val [NoZeroDivisors A] (hℓ : ℓ ≠ 2)
    {ω : DirichletCharacter A ℓ} (red : A →+* F) (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) :
    ω.Odd := by
  have h2 : ω (-1) * ω (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, MulChar.map_one]
  refine (mul_self_eq_one_iff.mp h2).resolve_left fun h ↦ hℓ ?_
  have h1 : (1 : F) = -1 := by
    have := hω (-1)
    rw [h, map_one, ZMod.natCast_val, ZMod.cast_neg_one, CharP.cast_eq_zero, zero_sub] at this
    exact this
  have h20 : ((2 : ℕ) : F) = 0 := by
    push_cast
    linear_combination h1
  exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff F ℓ 2).mp h20)

/-- **`ℓ Bₙ,ω⁻ⁿ ≡ -1` modulo `ℓ`.** Let `ω` be a character modulo the odd prime `ℓ` with values in
`A` that lifts reduction modulo `ℓ` along `red : A → F`, such as a Teichmüller character. Then
there are a natural number `D ≡ 1` modulo `ℓ` and `z ∈ A` with image `D ℓ Bₙ,ω⁻ⁿ` in `R` and
`red z = -1`. -/
theorem exists_natCast_mul_generalizedBernoulli_inv_pow_eq_and_map_eq_neg_one (hℓ : ℓ ≠ 2)
    {ω : DirichletCharacter A ℓ} (red : A →+* F) (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) (n : ℕ) :
    ∃ D : ℕ, D ≡ 1 [MOD ℓ] ∧ ∃ z : A,
      algebraMap A R z =
          D * (ℓ * generalizedBernoulli (((ω ^ n)⁻¹).ringHomComp (algebraMap A R)) n) ∧
        red z = -1 := by
  obtain ⟨D, hD, z, hz, hred⟩ :=
    exists_natCast_mul_generalizedBernoulli_eq_and_map_eq (R := R)
      ((Fact.out : ℓ.Prime).odd_of_ne_two hℓ) (ω ^ n)⁻¹ red n
  refine ⟨D, hD, z, hz, ?_⟩
  -- each nonzero residue contributes `a⁻ⁿ aⁿ = 1`, and `0` contributes `0`
  have hterm (a : ZMod ℓ) :
      red ((ω ^ n)⁻¹ a) * (a.val : F) ^ n = if a = 0 then 0 else 1 := by
    split_ifs with ha
    · rw [ha, MulChar.map_zero, map_zero, zero_mul]
    · obtain ⟨u, rfl⟩ := Ne.isUnit ha
      rw [← hω, ← map_pow, ← map_mul, ← MulChar.pow_apply_coe, ← MulChar.mul_apply,
        MulChar.inv_mul, MulChar.one_apply_coe, map_one]
  rw [hred, sum_congr rfl fun a _ ↦ hterm a, sum_ite, sum_const_zero, zero_add, sum_const,
    nsmul_eq_mul, mul_one, filter_ne', card_erase_of_mem (mem_univ 0), card_univ, ZMod.card,
    Nat.cast_sub (Fact.out : ℓ.Prime).one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]

/-- **`Bₙ,ω⁻ⁿ` is not `ℓ`-integral.** Let `ω` lift reduction modulo the odd prime `ℓ` along
`red : A → F`, and let `A → R` be injective. If `d Bₙ,ω⁻ⁿ` is the image of an element of `A`, then
`red d = 0`: the generalized Bernoulli number has valuation `-1` at the prime `ker red`. -/
theorem map_eq_zero_of_algebraMap_mul_generalizedBernoulli_inv_pow_eq (hℓ : ℓ ≠ 2)
    (hinj : Function.Injective (algebraMap A R)) {ω : DirichletCharacter A ℓ} (red : A →+* F)
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) {n : ℕ} {d y : A}
    (h : algebraMap A R d * generalizedBernoulli (((ω ^ n)⁻¹).ringHomComp (algebraMap A R)) n =
      algebraMap A R y) :
    red d = 0 := by
  obtain ⟨D, -, z, hz, hred⟩ :=
    exists_natCast_mul_generalizedBernoulli_inv_pow_eq_and_map_eq_neg_one (R := R) hℓ red hω n
  have hdz : d * z = D * ℓ * y := hinj (by
    rw [map_mul, hz, map_mul, map_mul, map_natCast, map_natCast, ← h]
    ring)
  have := congrArg red hdz
  rw [map_mul, hred, map_mul, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero F ℓ, mul_zero,
    zero_mul, mul_neg_one, neg_eq_zero] at this
  exact this

end PrimeModulus

end DirichletCharacter
