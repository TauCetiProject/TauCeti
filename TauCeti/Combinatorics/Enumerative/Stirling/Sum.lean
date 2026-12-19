/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# A finite second-kind Stirling summation identity

For an additive commutative monoid, the identity
`∑_{l ≤ j} S(j,l) • (l • g l + g (l+1)) = ∑_{l ≤ j+1} S(j+1,l) • g l`
uses Stirling numbers of the second kind (`Nat.stirlingSecond`). It drives the induction
expanding Euler iterates into ordinary derivatives weighted by powers of the coordinate.
The multiplicative form needs only a nonassociative semiring.

## Provenance

This construction generalizes the original formalization in
[PR #58967](https://github.com/TauCetiProject/TauCeti/pull/58967), specifically its
`TauCeti/Analysis/ODE/Complex/EulerOperator.lean` and
`TauCeti/Combinatorics/Enumerative/Stirling.lean` modules. The Euler operator and Stirling expansion
are extracted here into reusable calculus and combinatorics APIs.

-/

public section

open scoped BigOperators

namespace Nat

/-- The second-kind Stirling recurrence summed against any additive commutative-monoid sequence. -/
lemma sum_stirlingSecond_nsmul_add_shift {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (j : ℕ) :
    (∑ l ∈ Finset.range (j + 1), stirlingSecond j l • (l • g l + g (l + 1))) =
      ∑ l ∈ Finset.range (j + 2), stirlingSecond (j + 1) l • g l := by
  symm
  simpa [nsmul_add, stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self j)] using
    Finset.sum_range_succ_eq_sum_range_add (n := j + 1)
      (f := fun l ↦ stirlingSecond (j + 1) l • g l)
      (g := fun l ↦ stirlingSecond j l • (l • g l))
      (h := fun l ↦ stirlingSecond j l • g (l + 1))
      (by simp)
      (fun k _ ↦ by rw [stirlingSecond_succ_succ]; simp [add_nsmul, mul_nsmul])

/-- For second-kind Stirling numbers S, the sum of `S(j,l) * (l * g(l) + g(l+1))`
over `l ≤ j` equals the sum of `S(j+1,l) * g(l)` over `l ≤ j+1`.
The identity holds in every nonassociative semiring. -/
lemma sum_stirlingSecond_mul_add_shift {R : Type*} [NonAssocSemiring R]
    (g : ℕ → R) (j : ℕ) :
    (∑ l ∈ Finset.range (j + 1), (stirlingSecond j l : R) * ((l : R) * g l + g (l + 1))) =
      ∑ l ∈ Finset.range (j + 2), (stirlingSecond (j + 1) l : R) * g l := by
  simpa only [nsmul_eq_mul] using sum_stirlingSecond_nsmul_add_shift g j

end Nat
