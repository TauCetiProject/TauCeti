/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Primes
public import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import Mathlib.Tactic.Simproc.Factors

/-!
# The bad primes of an eigenform away from the level

A Hecke eigenform `f` away from the level `N` need not be new: it comes from a newform of level
`f.conductor ∣ N`, its primitive associate (`EigenformAwayFromLevel.primitiveAssociate`). Its bad
primes are those of the primitive associate, that is, the prime divisors of the primitive level
`f.conductor`, and not those of the ambient level `N`. So raising the level, which keeps the
conductor (`EigenformAwayFromLevel.conductor_levelRaise`), keeps them: a newform of level `11`
viewed at level `22` still has the single bad prime `11`.

## Main definitions

* `HeckeRing.GL2.EigenformAwayFromLevel.badPrimes`: the bad primes of the primitive associate.

## Main results

* `HeckeRing.GL2.EigenformAwayFromLevel.badPrimes_eq_primeFactors`: the bad primes are the prime
  factors of the conductor.
* `HeckeRing.GL2.EigenformAwayFromLevel.mem_badPrimes_iff_dvd`: a prime is bad exactly when it
  divides the conductor.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 5.8.3.
* The LMFDB Collaboration, *The L-functions and modular forms database*, knowl `cmf.bad_prime`,
  <https://www.lmfdb.org/knowledge/show/cmf.bad_prime>.
-/

public section

namespace HeckeRing.GL2

variable {N : ℕ} {k : ℤ}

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

/-- **A prime is bad exactly when it divides the primitive level.** -/
theorem mem_badPrimes_iff_dvd [NeZero N] (f : EigenformAwayFromLevel N k) {p : ℕ} :
    p ∈ f.badPrimes ↔ p.Prime ∧ p ∣ f.conductor :=
  f.primitiveAssociate.mem_badPrimes_iff_dvd

/-- The bad primes divide the ambient level. -/
theorem badPrimes_subset_primeFactors [NeZero N] (f : EigenformAwayFromLevel N k) :
    f.badPrimes ⊆ N.primeFactors := by
  rw [badPrimes_eq_primeFactors]
  exact Finset.coe_subset.mpr (Nat.primeFactors_mono f.conductor_dvd (NeZero.ne N))

end EigenformAwayFromLevel

/-! ### Checks -/

/-- At level `1` there are no bad primes. -/
example (f : EigenformAwayFromLevel 1 k) : f.badPrimes = ∅ := by
  simp

/-- At level `12` the bad primes are `2` and `3`, without multiplicities. -/
example (g : Newform 12 k) : g.toEigenformAwayFromLevel.badPrimes = {2, 3} := by
  simp [Nat.primeFactors]

/-- A newform of level `11` viewed at level `22` still has the single bad prime `11`, not `2`. -/
example (g : Newform 11 k) (d : ℕ) [NeZero d] (h : d * 11 ∣ 22) :
    (g.toEigenformAwayFromLevel.levelRaise d h).badPrimes = {11} := by
  simp only [EigenformAwayFromLevel.badPrimes_eq_primeFactors,
    EigenformAwayFromLevel.conductor_levelRaise, Newform.conductor_toEigenformAwayFromLevel,
    Nat.prime_eleven.primeFactors, Finset.coe_singleton]

end HeckeRing.GL2
