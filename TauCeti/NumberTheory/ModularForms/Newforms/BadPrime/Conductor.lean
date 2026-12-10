/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Primes
public import TauCeti.NumberTheory.ModularForms.Newforms.Conductor

/-!
# The bad primes of an eigenform away from the level

A Hecke eigenform `f` away from the level `N` need not be new: it comes from a newform of level
`f.conductor ∣ N`, its primitive associate (`EigenformAwayFromLevel.primitiveAssociate`). Its bad
primes are those of the primitive associate, that is, the prime divisors of the primitive level
`f.conductor`, and not those of the ambient level `N`. So raising the level keeps them: a newform
of level `11` viewed at level `22` still has the single bad prime `11`.

## Main definitions

* `HeckeRing.GL2.EigenformAwayFromLevel.badPrimes`: the bad primes of the primitive associate.

## Main results

* `HeckeRing.GL2.EigenformAwayFromLevel.badPrimes_eq_primeFactors`: the bad primes are the prime
  factors of the conductor.
* `HeckeRing.GL2.EigenformAwayFromLevel.badPrimes_levelRaise`: raising the level keeps them.
* `HeckeRing.GL2.Newform.badPrimes_toEigenformAwayFromLevel`: those of a newform are its own bad
  primes.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 5.8.3.
* The LMFDB Collaboration, *The L-functions and modular forms database*, knowl `cmf.bad_prime`,
  <https://www.lmfdb.org/knowledge/show/cmf.bad_prime>.
-/

public section

namespace HeckeRing.GL2

variable {N M : ℕ} {k : ℤ}

namespace EigenformAwayFromLevel

/-- The **bad primes** of a Hecke eigenform away from the level: those of its primitive associate,
the prime divisors of its primitive level `f.conductor` (`badPrimes_eq_primeFactors`). -/
noncomputable def badPrimes [NeZero N] (f : EigenformAwayFromLevel N k) : Set ℕ :=
  f.primitiveAssociate.badPrimes

/-- **The bad primes are the prime factors of the primitive level.** -/
@[simp]
theorem badPrimes_eq_primeFactors [NeZero N] (f : EigenformAwayFromLevel N k) :
    f.badPrimes = f.conductor.primeFactors :=
  f.primitiveAssociate.badPrimes_eq_primeFactors

/-- The bad primes divide the ambient level. -/
theorem badPrimes_subset_primeFactors [NeZero N] (f : EigenformAwayFromLevel N k) :
    f.badPrimes ⊆ N.primeFactors := by
  rw [badPrimes_eq_primeFactors]
  exact Finset.coe_subset.mpr (Nat.primeFactors_mono f.conductor_dvd (NeZero.ne N))

/-- **Raising the level keeps the bad primes.** -/
theorem badPrimes_levelRaise [NeZero M] [NeZero N] (d : ℕ) [NeZero d] (h : d * M ∣ N)
    (f : EigenformAwayFromLevel M k) : (f.levelRaise d h).badPrimes = f.badPrimes := by
  simp

end EigenformAwayFromLevel

/-- **The bad primes of a newform, as an eigenform away from the level, are its own.** -/
theorem Newform.badPrimes_toEigenformAwayFromLevel [NeZero N] (g : Newform N k) :
    g.toEigenformAwayFromLevel.badPrimes = g.badPrimes := by
  simp

/-! ### Checks -/

/-- At level `1` there are no bad primes. -/
example (f : EigenformAwayFromLevel 1 k) : f.badPrimes = ∅ := by
  simp

/-- At level `12` the bad primes are `2` and `3`, without multiplicities. -/
example (g : Newform 12 k) : g.toEigenformAwayFromLevel.badPrimes = {2, 3} := by
  have : Nat.primeFactors 12 = {2, 3} := by
    rw [show 12 = 2 ^ 2 * 3 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two, Nat.prime_three.primeFactors]
    decide
  simp [this]

/-- A newform of level `11` viewed at level `22` still has the single bad prime `11`, not `2`. -/
example (g : Newform 11 k) (d : ℕ) [NeZero d] (h : d * 11 ∣ 22) :
    (g.toEigenformAwayFromLevel.levelRaise d h).badPrimes = {11} := by
  simp [Nat.prime_eleven.primeFactors]

end HeckeRing.GL2
