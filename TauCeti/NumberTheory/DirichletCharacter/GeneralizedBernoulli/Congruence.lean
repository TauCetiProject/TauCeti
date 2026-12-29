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
`ℚ`-algebra `R` through `A → R`. For the generalized Bernoulli number
`Bₙ,χ = Nⁿ⁻¹ ∑ₐ χ(a) Bₙ(ã / N)`, the multiple `N Bₙ,χ` is integral at the primes dividing `N`,
and modulo `N` it is a character sum:

`N Bₙ,χ ≡ ∑ₐ χ(a) aⁿ  (mod N)`.

Indeed `Nⁿ Bₙ(x / N) = ∑ᵢ (n choose i) Bᵢ xⁿ⁻ⁱ Nⁱ`, and by von Staudt–Clausen every term with
`i ≥ 1` is integral at the primes dividing `N` and divisible by `N` (`B₁ = -1/2` needs `N` odd).
Since the denominators of the Bernoulli numbers contain other primes, the congruence is stated
after multiplying by a natural number `D ≡ 1` modulo `N`, as an identity in `R`: `D N Bₙ,χ` is
the image of the element `∑ₐ χ(a) aⁿ + N w` of `A`.

At an odd prime `ℓ`, let `red : A → F` be a ring homomorphism to a ring of characteristic `ℓ` and
`ω` a character lifting reduction modulo `ℓ`, that is `red (ω a) = a`, such as the Teichmüller
character attached to a prime above `ℓ`. The character sum for `χ = ω⁻ⁿ` counts the nonzero
residues, so

`ℓ Bₙ,ω⁻ⁿ ≡ ℓ - 1 ≡ -1  (mod ker red)`.

In particular `Bₙ,ω⁻ⁿ` is not integral at `ker red`: when `A → R` is injective, every `d ∈ A`
with `d Bₙ,ω⁻ⁿ` in the image of `A` lies in `ker red`. When `ker red` is prime, with valuations
normalized by `v(ℓ) = 1`, the congruence `ℓ Bₙ,ω⁻ⁿ ≡ -1` says that `Bₙ,ω⁻ⁿ` has valuation exactly
`-1` there. This is the Kummer–von Staudt input of Ribet's construction of an Eisenstein series
of character `ω⁻ⁿ` congruent to `1`, whose constant term `L(1 - n, ω⁻ⁿ) / 2 = -Bₙ,ω⁻ⁿ / (2n)`
therefore has negative valuation.

## Main results

* `DirichletCharacter.exists_algebraMap_sum_add_mul_eq_natCast_mul_generalizedBernoulli`:
  `N Bₙ,χ ≡ ∑ₐ χ(a) aⁿ (mod N)` for odd `N`.
*
  `DirichletCharacter.exists_algebraMap_eq_natCast_mul_generalizedBernoulli_inv_pow_and_map_eq_neg_one`:
  `ℓ Bₙ,ω⁻ⁿ ≡ -1 (mod ker red)` for `ω` lifting reduction modulo `ℓ`.
* `DirichletCharacter.map_eq_zero_of_algebraMap_mul_generalizedBernoulli_inv_pow_eq`:
  for injective `A → R`, if `d Bₙ,ω⁻ⁿ` is the image of an element of `A`, then `red d = 0`.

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

variable {N : ℕ} [NeZero N]

/-- **`N Bₙ,χ` modulo an odd modulus `N`.** For a character `χ` modulo the odd number `N` with
values in `A`, read in the `ℚ`-algebra `R`, there are a natural number `D ≡ 1` modulo `N` and
`w ∈ A` such that `∑ₐ χ(a) aⁿ + N w ∈ A` has image `D N Bₙ,χ` in `R`. -/
theorem exists_algebraMap_sum_add_mul_eq_natCast_mul_generalizedBernoulli (hN : _root_.Odd N)
    (χ : DirichletCharacter A N) (n : ℕ) :
    ∃ D : ℕ, D ≡ 1 [MOD N] ∧ ∃ w : A,
      algebraMap A R (∑ a : ZMod N, χ a * (a.val : A) ^ n + N * w) =
        D * (N * generalizedBernoulli (χ.ringHomComp (algebraMap A R)) n) := by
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
    field_simp
    linear_combination (D : ℚ) ^ t * this
  -- each `c a` is congruent to `aⁿ` modulo `N`
  have hdvd (a : ZMod N) : (N : ℤ) ∣ c a - (a.val : ℤ) ^ n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hD1 : (D : ZMod N) ^ (t + 1) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ N).mpr (Nat.ModEq.pow_totient hD)
      rw [ht] at this
      push_cast at this
      exact this
    have hrep : (rep a : ZMod N) = a := by
      by_cases ha : a = 0 <;> simp [rep, ha]
    push_cast [c, hrep, ZMod.natCast_self, ZMod.natCast_zmod_val]
    linear_combination (a : ZMod N) ^ n * hD1
  choose e he using hdvd
  refine ⟨D ^ N.totient, Nat.ModEq.pow_totient hD, ∑ a : ZMod N, χ a * (e a : A), ?_⟩
  rw [mul_sum, ← sum_add_distrib, generalizedBernoulli_def, map_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  have hca : (c a : A) = (a.val : A) ^ n + N * e a := by
    have := congrArg (Int.cast (R := A)) (he a)
    push_cast at this
    linear_combination this
  have hcR := congrArg (algebraMap ℚ R) (hc a)
  rw [map_intCast, ← map_intCast (algebraMap A R), hca] at hcR
  simp only [MulChar.ringHomComp_apply, map_add, map_mul, map_natCast, rep] at hcR ⊢
  linear_combination -algebraMap A R (χ a) * hcR

end OddModulus

section PrimeModulus

variable {ℓ : ℕ} [Fact ℓ.Prime] [CharP F ℓ]

/-- **`ℓ Bₙ,ω⁻ⁿ ≡ -1` modulo `ker red`.** Let `ω` be a character modulo the odd prime `ℓ` with
values in `A` that lifts reduction modulo `ℓ` along `red : A → F`, such as a Teichmüller
character. Then there are a natural number `D ≡ 1` modulo `ℓ` and `z ∈ A` with image `D ℓ Bₙ,ω⁻ⁿ`
in `R` and `red z = -1`. -/
theorem exists_algebraMap_eq_natCast_mul_generalizedBernoulli_inv_pow_and_map_eq_neg_one
    (hℓ : ℓ ≠ 2) {ω : DirichletCharacter A ℓ} (red : A →+* F)
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) (n : ℕ) :
    ∃ D : ℕ, D ≡ 1 [MOD ℓ] ∧ ∃ z : A,
      algebraMap A R z =
          D * (ℓ * generalizedBernoulli (((ω ^ n)⁻¹).ringHomComp (algebraMap A R)) n) ∧
        red z = -1 := by
  obtain ⟨D, hD, w, hw⟩ :=
    exists_algebraMap_sum_add_mul_eq_natCast_mul_generalizedBernoulli (R := R)
      ((Fact.out : ℓ.Prime).odd_of_ne_two hℓ) (ω ^ n)⁻¹ n
  refine ⟨D, hD, _, hw, ?_⟩
  -- each nonzero residue contributes `a⁻ⁿ aⁿ = 1`, and `0` contributes `0`
  have hterm (a : ZMod ℓ) :
      red ((ω ^ n)⁻¹ a) * (a.val : F) ^ n = (1 : DirichletCharacter F ℓ) a := by
    by_cases ha : a = 0
    · rw [ha, MulChar.map_zero, map_zero, zero_mul, MulChar.map_zero]
    · obtain ⟨u, rfl⟩ := Ne.isUnit ha
      have hu : (ω ^ n)⁻¹ u * (ω ^ n) u = 1 := by
        rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply_coe]
      simpa [← hω, MulChar.pow_apply_coe] using congrArg red hu
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_mul,
    add_zero]
  rw [sum_congr rfl fun a _ ↦ hterm a, MulChar.sum_one_eq_card_units, ZMod.card_units,
    Nat.cast_sub (Fact.out : ℓ.Prime).one_le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]

/-- **`Bₙ,ω⁻ⁿ` is not integral at `ker red`.** Let `ω` lift reduction modulo the odd prime `ℓ`
along `red : A → F`, and let `A → R` be injective. If `d Bₙ,ω⁻ⁿ` is the image of an element of
`A`, then `red d = 0`: every `d` clearing the denominator of `Bₙ,ω⁻ⁿ` lies in `ker red`. -/
theorem map_eq_zero_of_algebraMap_mul_generalizedBernoulli_inv_pow_eq (hℓ : ℓ ≠ 2)
    (hinj : Function.Injective (algebraMap A R)) {ω : DirichletCharacter A ℓ} (red : A →+* F)
    (hω : ∀ a : ZMod ℓ, red (ω a) = a.val) {n : ℕ} {d y : A}
    (h : algebraMap A R d * generalizedBernoulli (((ω ^ n)⁻¹).ringHomComp (algebraMap A R)) n =
      algebraMap A R y) :
    red d = 0 := by
  obtain ⟨D, -, z, hz, hred⟩ :=
    exists_algebraMap_eq_natCast_mul_generalizedBernoulli_inv_pow_and_map_eq_neg_one (R := R) hℓ
      red hω n
  have hdz : d * z = D * ℓ * y := hinj (by
    simp only [map_mul, map_natCast, hz, ← h]
    ring)
  simpa [hred] using congrArg red hdz

end PrimeModulus

end DirichletCharacter
