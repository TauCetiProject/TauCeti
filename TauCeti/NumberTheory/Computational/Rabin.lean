/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Rabin's irreducibility criterion

Let `F` be a finite field with `q` elements and `f ∈ F[X]` monic of degree `n > 0`. Rabin's
criterion says that `f` is irreducible exactly when `f ∣ X ^ q ^ n - X` and `f` is coprime to
`X ^ q ^ (n / s) - X` for every prime `s ∣ n`. Only the prime divisors of `n` are tested, so the
test costs one divisibility check and one gcd per prime factor of `n`.

Mathlib proves the version that tests every proper divisor `m` of `n`
(`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime`). The prime-divisor version
follows from it: for a proper divisor `m` of `n`, a prime `s` dividing `n / m` divides `n` and
satisfies `m ∣ n / s`, so `X ^ q ^ m - X` divides `X ^ q ^ (n / s) - X`, and coprimality with
`f` passes to that divisor.

## Main definitions

* `TauCeti.Computational.RabinCriterion`: Rabin's conditions on a polynomial over a finite field.

## Main results

* `TauCeti.Computational.rabin_iff_irreducible`: a monic polynomial over a finite field satisfies
  Rabin's conditions exactly when it is irreducible.

The file ends with computed checks: `X ^ 2 + X + 1` over `ZMod 2` passes, every `X - C a` passes,
and `X ^ 2 + 1` over `ZMod 5` fails because it divides `X ^ 5 - X`.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Exercise 20.2(a),
  p. 524; Theorem 19.10, p. 513; Algorithm IPT and Theorem 20.1, §20.1, p. 523.
-/

public section

namespace TauCeti.Computational

open Polynomial

/-- Rabin's irreducibility conditions: `f` is monic of positive degree `n`, divides
`X ^ q ^ n - X`, and is coprime to `X ^ q ^ (n / s) - X` for every prime `s ∣ n`. -/
structure RabinCriterion {F : Type*} [Field F] [Finite F] (f : F[X]) : Prop where
  /-- The polynomial is monic. -/
  monic : f.Monic
  /-- The polynomial has positive degree. -/
  natDegree_pos : 0 < f.natDegree
  /-- The polynomial divides `X ^ q ^ n - X`. -/
  dvd_frobenius : f ∣ X ^ (Nat.card F ^ f.natDegree) - X
  /-- The polynomial is coprime to `X ^ q ^ (n / s) - X` for every prime `s ∣ n`. -/
  coprime : ∀ s ∈ f.natDegree.primeFactors,
    IsCoprime (X ^ (Nat.card F ^ (f.natDegree / s)) - X) f

/-- **Rabin's irreducibility criterion.** A monic polynomial over a finite field satisfies
`RabinCriterion` exactly when it is irreducible. -/
theorem rabin_iff_irreducible {F : Type*} [Field F] [Finite F] (f : F[X]) (hf : f.Monic) :
    RabinCriterion f ↔ Irreducible f := by
  constructor
  · intro h
    refine (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime h.natDegree_pos).2
      ⟨h.dvd_frobenius, fun m ⟨k, hk⟩ hmn ↦ ?_⟩
    -- The cofactor `k = n / m` is not `1`; a prime `s ∣ k` divides `n`, and `m ∣ n / s`.
    obtain ⟨s, hs, hsk⟩ := Nat.exists_prime_and_dvd (n := k) (by rintro rfl; simp [hk] at hmn)
    have hsn : s ∈ f.natDegree.primeFactors := Nat.mem_primeFactors.2
      ⟨hs, hk ▸ dvd_mul_of_dvd_right hsk m, h.natDegree_pos.ne'⟩
    have hm : m ∣ f.natDegree / s := Nat.dvd_div_of_mul_dvd_right (hk ▸ mul_dvd_mul_left m hsk)
    exact (h.coprime s hsn).symm.of_isCoprime_of_dvd_right (dvd_pow_pow_sub_self_of_dvd hm)
  · intro hi
    have hn := hi.natDegree_pos
    refine ⟨hf, hn, hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl, fun s hs ↦ ?_⟩
    exact (((irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hn).1 hi).2 _
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hs))
      (Nat.div_lt_self hn (Nat.prime_of_mem_primeFactors hs).one_lt).ne).symm

/-- Over `ZMod 2`, `X ^ 2 + X + 1` passes: `X ^ 4 - X = (X ^ 2 + X + 1) * (X ^ 2 - X)`, and
`1 * (X ^ 2 - X) + 1 * (X ^ 2 + X + 1) = 1` in characteristic `2`. -/
example : RabinCriterion (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  refine ⟨by monicity!, by rw [hdeg]; norm_num, ?_, fun s hs ↦ ?_⟩
  · rw [hdeg, Nat.card_zmod]
    exact ⟨X ^ 2 - X, by ring⟩
  · rw [hdeg, Nat.prime_two.primeFactors, Finset.mem_singleton] at hs
    subst hs
    rw [hdeg, Nat.card_zmod, Nat.div_self two_pos, pow_one]
    exact ⟨1, 1, by linear_combination X ^ 2 * CharTwo.two_eq_zero (R := (ZMod 2)[X])⟩

/-- Every monic linear polynomial over a finite field passes. -/
example {F : Type*} [Field F] [Finite F] (a : F) : RabinCriterion (X - C a) :=
  (rabin_iff_irreducible _ (monic_X_sub_C a)).2 (irreducible_X_sub_C a)

/-- `5` is prime, so `ZMod 5` is a field. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `ZMod 5`, `X ^ 2 + 1` fails: it divides `X ^ 5 - X = (X ^ 2 + 1) * (X ^ 3 - X)`, so it is
not coprime to `X ^ 5 - X`. -/
example : ¬ RabinCriterion (X ^ 2 + 1 : (ZMod 5)[X]) := by
  have hdeg : (X ^ 2 + 1 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
  intro h
  have hcop := h.coprime 2 (by simp [hdeg, Nat.prime_two])
  rw [hdeg, Nat.card_zmod, Nat.div_self two_pos, pow_one] at hcop
  have hu := hcop.symm.isUnit_of_dvd ⟨X ^ 3 - X, by ring⟩
  simpa [hdeg] using natDegree_eq_zero_of_isUnit hu

end TauCeti.Computational
