/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Monomial
import TauCeti.RingTheory.Binomial

/-!
# Plethysm with small alphabets of monomials

Checks of `TauCeti.SymmetricFunction.plethysmMonoidAlgebra`, the plethysm `f ↦ f[P]` with an
integral combination `P` of monomials of a commutative monoid `N`:

* Elements of `N` are letters: `p₂[[q]] = [q]²`, and `e₂[1 + [q]] = [q]` and
  `h₂[1 + [q]] = 1 + [q] + [q]²` are the values at the two letters `1` and `[q]`.
* Integers count letters: `h₂[2] = 3`.
* A negative multiplicity is not a letter with a negative value: `hₙ[-1] = 0` for `n ≥ 2` and
  `p₂[-1] = -1`, while at one variable equal to `-1` the values of `h₂` and `p₂` are `1`.

## References

* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

namespace TauCeti.Examples

open TauCeti.SymmetricFunction TauCeti.PreLambdaStructure _root_.MonoidAlgebra

variable {N : Type*} [CommMonoid N]

/-- `hₙ[-1] = 0` for `n ≥ 2`. -/
example {n : ℕ} (hn : 2 ≤ n) :
    plethysmMonoidAlgebra ℤ (-1 : MonoidAlgebra ℤ N) (DirectSum.of _ n (stableHsymm ℤ n)) = 0 := by
  rw [plethysmMonoidAlgebra_of_stableHsymm, neg_neg, ← map_one (of ℤ N),
    (isLine_lineMonomial_of isLine_binomial_one 1).lambda_eq_zero hn, mul_zero, map_zero]

/-- `p₂[[q]] = [q]²` for a letter `q`. -/
example (q : N) :
    plethysmMonoidAlgebra ℤ (of ℤ N q) (DirectSum.of _ 2 (stablePsum ℤ two_ne_zero)) =
      of ℤ N q ^ 2 := by
  simp [of_apply]

/-- `p₂[-1] = -1`. -/
example :
    plethysmMonoidAlgebra ℤ (-1 : MonoidAlgebra ℤ N) (DirectSum.of _ 2 (stablePsum ℤ two_ne_zero)) =
      -1 := by
  simp [one_def]

/-- `e₂[1 + [q]] = [q]`. -/
example (q : N) :
    plethysmMonoidAlgebra ℤ (of ℤ N 1 + of ℤ N q) (DirectSum.of _ 2 (stableEsymm ℤ 2)) =
      of ℤ N q := by
  rw [plethysmMonoidAlgebra_of_stableEsymm, lambda_add]
  simp [Finset.Nat.antidiagonal_succ, Ring.choose_one_of_two_le ℤ (le_refl 2)]

/-- `h₂[1 + [q]] = 1 + [q] + [q]²`, the value of `h₂` at the two letters `1` and `[q]`. -/
example (q : N) :
    plethysmMonoidAlgebra ℤ (of ℤ N 1 + of ℤ N q) (DirectSum.of _ 2 (stableHsymm ℤ 2)) =
      of ℤ N 1 + of ℤ N q + of ℤ N q ^ 2 := by
  rw [plethysmMonoidAlgebra_of_stableHsymm, neg_add, lambda_add]
  simp only [(isLine_lineMonomial_of isLine_binomial_one _).lambda_neg]
  simp [Finset.Nat.antidiagonal_succ, add_comm]

/-- Integers count letters: `h₂[2] = 3`. -/
example :
    plethysmMonoidAlgebra ℤ (2 : MonoidAlgebra ℤ N) (DirectSum.of _ 2 (stableHsymm ℤ 2)) = 3 := by
  have h2 : (2 : MonoidAlgebra ℤ N) = of ℤ N 1 + of ℤ N 1 := by
    rw [map_one, one_add_one_eq_two]
  rw [h2, plethysmMonoidAlgebra_of_stableHsymm, neg_add, lambda_add]
  simp only [(isLine_lineMonomial_of isLine_binomial_one _).lambda_neg]
  simp [Finset.Nat.antidiagonal_succ, ← one_def]
  norm_num

end TauCeti.Examples
