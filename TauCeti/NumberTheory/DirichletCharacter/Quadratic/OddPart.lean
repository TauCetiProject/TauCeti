/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Data.Nat.Squarefree
import TauCeti.Data.Nat.Prime.Finset
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# The odd part of a primitive quadratic conductor is squarefree

If `p` is odd and `p ^ 2` divides `N`, then `N / p` has the same prime factors as `N`
(`Nat.primeFactors_div_of_sq_dvd`) and, for `N ≠ 0`, the quotient of `N` by `N / p` is the odd
number `p`. So a character whose square is trivial factors through `N / p`, by
`DirichletCharacter.factorsThrough_of_pow_eq_one_of_primeFactors_subset`.

For a primitive such character, the exponent of every odd prime in `Nat.factorization` of the level
is at most one. At a nonzero level this says that no odd prime divides the level twice: the odd part
`N / 2 ^ v₂(N)` is squarefree. With the dyadic bound
`DirichletCharacter.IsPrimitive.factorization_two_eq_zero_or_two_or_three_of_sq_eq_one`, this
gives the shape of a primitive quadratic conductor.

The results are proved for characters of order dividing two with values in any commutative
monoid with zero, and specialised to quadratic characters with values in a commutative ring.

## Main results

* `DirichletCharacter.factorsThrough_div_of_sq_eq_one`: a character of order dividing two at a
  level divisible by `p ^ 2`, for odd `p`, factors through `N / p`.
* `DirichletCharacter.IsPrimitive.factorization_le_one_of_sq_eq_one`: for a primitive character of
  order dividing two at any level `N`, `N.factorization p ≤ 1` for every `p ≠ 2`.
* `DirichletCharacter.IsPrimitive.squarefree_ordCompl_two_of_sq_eq_one`,
  `DirichletCharacter.IsPrimitive.squarefree_ordCompl_two`: the odd part of the nonzero level of
  a primitive character of order dividing two, in particular of a primitive quadratic character,
  is squarefree.

## References

M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short
character sums*, Annals of Mathematics 191 (2020), §6, proof of Proposition 6.1, p. 372, uses
this shape of a primitive quadratic conductor.
-/

public section

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

/-- A character of order dividing two at a level `N` divisible by `p ^ 2`, for odd `p`, factors
through `N / p`. -/
theorem factorsThrough_div_of_sq_eq_one (χ : DirichletCharacter R N)
    (hχ : χ ^ 2 = 1) {p : ℕ} (hp : _root_.Odd p) (hN : p ^ 2 ∣ N) :
    χ.FactorsThrough (N / p) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [Nat.zero_div]
    exact FactorsThrough.same_level χ
  have hpN : p ∣ N := (dvd_pow_self p two_ne_zero).trans hN
  refine factorsThrough_of_pow_eq_one_of_primeFactors_subset (Nat.div_dvd_of_dvd hpN)
    (Nat.primeFactors_div_of_sq_dvd hN).symm.subset ?_ hχ
  rw [Nat.div_div_self hpN hN0]
  exact Nat.coprime_two_left.2 hp

/-- **The exponent of an odd prime in the level of a primitive character of order dividing two is at
most one.** For a prime `p ≠ 2` and a nonzero level `N` this says that `p ^ 2` does not divide `N`.
At level zero, and for `p` not prime, the bound holds because `Nat.factorization` is zero there. -/
theorem IsPrimitive.factorization_le_one_of_sq_eq_one {χ : DirichletCharacter R N}
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) {p : ℕ} (hp2 : p ≠ 2) :
    N.factorization p ≤ 1 := by
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime N hp]
  by_cases hN : N = 0
  · simp [hN]
  let : NeZero N := ⟨hN⟩
  by_contra h
  have hp2N : p ^ 2 ∣ N := (hp.pow_dvd_iff_le_factorization hN).mpr (by omega)
  have hlt := (factorsThrough_div_iff_factorization_conductor_lt hp
    ((dvd_pow_self p two_ne_zero).trans hp2N) χ).mp
    (χ.factorsThrough_div_of_sq_eq_one hsq (hp.odd_of_ne_two hp2) hp2N)
  rw [(isPrimitive_def χ).mp hχ] at hlt
  exact lt_irrefl _ hlt

/-- **The odd part of a primitive conductor of order dividing two is squarefree.** For a
primitive character of order dividing two at a nonzero level `N`, the odd part
`N / 2 ^ v₂(N)` of `N` is squarefree. -/
theorem IsPrimitive.squarefree_ordCompl_two_of_sq_eq_one [NeZero N]
    {χ : DirichletCharacter R N} (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    Squarefree (ordCompl[2] N) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.ordCompl_pos 2 (NeZero.ne N)).ne',
    Nat.factorization_ordCompl]
  intro p
  by_cases hp2 : p = 2
  · simp [hp2]
  rw [Finsupp.erase_ne hp2]
  exact hχ.factorization_le_one_of_sq_eq_one hsq hp2

/-- **The odd part of a primitive quadratic conductor is squarefree.** For a primitive quadratic
character `χ` of nonzero level `N` with values in a commutative ring, the odd part
`N / 2 ^ v₂(N)` of `N` is squarefree. -/
theorem IsPrimitive.squarefree_ordCompl_two {S : Type*} [CommRing S] [NeZero N]
    {χ : DirichletCharacter S N} (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    Squarefree (ordCompl[2] N) :=
  hχ.squarefree_ordCompl_two_of_sq_eq_one hquad.sq_eq_one

end DirichletCharacter
