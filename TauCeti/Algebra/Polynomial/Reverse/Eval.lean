/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The value of a reflected polynomial as a sum

For a polynomial `p` of degree at most `N`, the value at `x` of the reflection `p.reflect N` is
`∑ i ≤ N, pᵢ x ^ (N - i)`: the coefficients of `p` keep their order and the exponents run
backwards. These are the analogues for `p.reflect N` of Mathlib's `Polynomial.eval₂_eq_sum_range'`,
`Polynomial.eval_eq_sum_range'` and `Polynomial.aeval_eq_sum_range'`.

* `Polynomial.eval₂_reflect_eq_sum_range`: the value along a ring homomorphism of semirings.
* `Polynomial.eval_reflect_eq_sum_range`: the value at a point of the coefficient semiring.
* `Polynomial.aeval_reflect_eq_sum_range`: the value at a point of an algebra.
-/

public section

namespace Polynomial

variable {R S : Type*}

/-- For `p` of degree at most `N`, the reflection `p.reflect N`, evaluated at `x` along a ring
homomorphism `f`, is `∑ i ≤ N, f pᵢ * x ^ (N - i)`. -/
theorem eval₂_reflect_eq_sum_range [Semiring R] [Semiring S] (f : R →+* S) {p : R[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (x : S) :
    (p.reflect N).eval₂ f x = ∑ i ∈ Finset.range (N + 1), f (p.coeff i) * x ^ (N - i) := by
  rw [eval₂_eq_sum_range' f (Nat.lt_succ_of_le (natDegree_reflect_le.trans (max_le le_rfl hp))),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp [coeff_reflect, Nat.sub_sub_self hi]

/-- For `p` of degree at most `N`, the value of the reflection `p.reflect N` at `x` is
`∑ i ≤ N, pᵢ * x ^ (N - i)`. -/
theorem eval_reflect_eq_sum_range [Semiring R] {p : R[X]} {N : ℕ} (hp : p.natDegree ≤ N) (x : R) :
    (p.reflect N).eval x = ∑ i ∈ Finset.range (N + 1), p.coeff i * x ^ (N - i) :=
  eval₂_reflect_eq_sum_range (RingHom.id R) hp x

/-- For `p` of degree at most `N`, the value of the reflection `p.reflect N` at a point `x` of an
algebra is `∑ i ≤ N, pᵢ • x ^ (N - i)`. -/
theorem aeval_reflect_eq_sum_range [CommSemiring R] [Semiring S] [Algebra R S] {p : R[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) (x : S) :
    aeval x (p.reflect N) = ∑ i ∈ Finset.range (N + 1), p.coeff i • x ^ (N - i) := by
  simp_rw [Algebra.smul_def]
  exact eval₂_reflect_eq_sum_range (algebraMap R S) hp x

end Polynomial
