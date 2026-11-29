/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Polynomial solutions of Gauss's hypergeometric equation

For a polynomial `r`, the left side of Gauss's hypergeometric equation (DLMF 15.10.1)

`X (1 - X) r'' + (c - (a + b + 1) X) r' - a b r`

has the coefficient `(k + 1) (c + k) rₖ₊₁ - (a + k) (b + k) rₖ` at `Xᵏ`. So when `c` is not a
nonpositive integer, a polynomial solution is determined by its constant coefficient: it is
`r(0)` times the hypergeometric coefficients `(a)ₖ (b)ₖ / ((c)ₖ k!)`. The terminating series
`∑_{k ≤ N} (-N)ₖ (b)ₖ / ((c)ₖ k!) Xᵏ` is such a solution, and when `a + b + 1 = 2 c` the equation is
invariant under the reflection `X ↦ 1 - X`.

## Main results

* `TauCeti.coeff_gaussEquation`: the coefficients of the left side of Gauss's equation.
* `TauCeti.coeff_eq_coeff_zero_mul_of_gaussEquation`: a polynomial solution is its constant
  coefficient times the hypergeometric coefficients.
* `TauCeti.gaussEquation_of_coeff_eq`: a polynomial whose coefficients are the hypergeometric
  coefficients solves Gauss's equation.
* `TauCeti.coeff_sum_ordinaryHypergeometricCoefficient`: the terminating series
  `∑_{k ≤ N} (-N)ₖ (b)ₖ / ((c)ₖ k!) Xᵏ` has the hypergeometric coefficients.
* `TauCeti.gaussEquation_comp_one_sub_X`: the reflection symmetry for `a + b + 1 = 2 c`.

## References

* NIST Digital Library of Mathematical Functions, equations 15.2.1 and 15.10.1.
-/

public section

open Polynomial

open scoped Nat

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

/-- The coefficient of `Xᵏ` in `X (1 - X) r'' + (c - (a + b + 1) X) r' - a b r`, the left side of
Gauss's hypergeometric equation, is `(k + 1) (c + k) rₖ₊₁ - (a + k) (b + k) rₖ`. -/
theorem coeff_gaussEquation (a b c : R) (r : R[X]) (k : ℕ) :
    (X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
        C (a * b) * r).coeff k =
      (k + 1) * (c + k) * r.coeff (k + 1) - (a + k) * (b + k) * r.coeff k := by
  have h : X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
      C (a * b) * r = X * derivative (derivative r) - X * (X * derivative (derivative r)) +
        C c * derivative r - C (a + b + 1) * (X * derivative r) - C (a * b) * r := by ring
  rw [h]
  rcases k with _ | _ | k <;>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      coeff_derivative] <;>
    push_cast <;> ring

/-- When `a + b + 1 = 2 c`, the left side of Gauss's hypergeometric equation commutes with the
reflection `X ↦ 1 - X`: the operator applied to `r (1 - X)` is the operator applied to `r`,
composed with `1 - X`. -/
theorem gaussEquation_comp_one_sub_X {a b c : R} (h : a + b + 1 = 2 * c) (r : R[X]) :
    X * (1 - X) * derivative (derivative (r.comp (1 - X))) +
        (C c - C (a + b + 1) * X) * derivative (r.comp (1 - X)) - C (a * b) * r.comp (1 - X) =
      (X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
        C (a * b) * r).comp (1 - X) := by
  simp only [derivative_comp_one_sub_X, derivative_neg, neg_neg, h, map_mul, sub_comp, add_comp,
    mul_comp, X_comp, C_comp, one_comp]
  rw [show (C 2 : R[X]) = 2 from rfl]
  ring

end CommRing

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- **Polynomial solutions of Gauss's equation.** If `c` is not a nonpositive integer and the
polynomial `r` satisfies `X (1 - X) r'' + (c - (a + b + 1) X) r' = a b r`, then each coefficient of
`r` is `r(0)` times the hypergeometric coefficient `(a)ₖ (b)ₖ / ((c)ₖ k!)`. -/
theorem coeff_eq_coeff_zero_mul_of_gaussEquation {a b c : K} (hc : ∀ k : ℕ, (k : K) ≠ -c)
    {r : K[X]} (hr : X * (1 - X) * derivative (derivative r) +
      (C c - C (a + b + 1) * X) * derivative r - C (a * b) * r = 0) (k : ℕ) :
    r.coeff k = r.coeff 0 * ordinaryHypergeometricCoefficient a b c k := by
  induction k with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k ih =>
    have hk := coeff_gaussEquation a b c r k
    rw [hr, coeff_zero, ih] at hk
    have hk₁ : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    have hk₂ : c + k ≠ 0 := fun h ↦ hc k (by linear_combination h)
    rw [ordinaryHypergeometricCoefficient_add_one]
    field_simp
    linear_combination -hk

omit [CharZero K] in
/-- The coefficients of the terminating hypergeometric polynomial
`∑_{k ≤ N} (-N)ₖ (b)ₖ / ((c)ₖ k!) Xᵏ` are the hypergeometric coefficients, for every `k`: past
`N` both vanish. -/
theorem coeff_sum_ordinaryHypergeometricCoefficient (N : ℕ) (b c : K) (k : ℕ) :
    (∑ j ∈ Finset.range (N + 1), C (ordinaryHypergeometricCoefficient (-N : K) b c j) * X ^ j).coeff
      k = ordinaryHypergeometricCoefficient (-N : K) b c k := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · simp [ascPochhammer_eval_neg_natCast_of_lt (not_lt.mp hk |>.trans_lt' (Nat.lt_succ_self N))]

/-- **Gauss's equation for the hypergeometric coefficients.** If `c` is not a nonpositive integer
and the coefficients of the polynomial `r` are the hypergeometric coefficients
`(a)ₖ (b)ₖ / ((c)ₖ k!)`, as for the terminating series of
`TauCeti.coeff_sum_ordinaryHypergeometricCoefficient`, then
`X (1 - X) r'' + (c - (a + b + 1) X) r' = a b r`. -/
theorem gaussEquation_of_coeff_eq {a b c : K} (hc : ∀ k : ℕ, (k : K) ≠ -c) {r : K[X]}
    (hr : ∀ k, r.coeff k = ordinaryHypergeometricCoefficient a b c k) :
    X * (1 - X) * derivative (derivative r) + (C c - C (a + b + 1) * X) * derivative r -
      C (a * b) * r = 0 := by
  ext k
  rw [coeff_gaussEquation, coeff_zero, hr, hr, ordinaryHypergeometricCoefficient_add_one]
  have hk₁ : (k : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have hk₂ : c + k ≠ 0 := fun h ↦ hc k (by linear_combination h)
  field_simp
  ring

end Field

end TauCeti
