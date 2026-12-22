/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli

/-!
# The diagonal of the classical modular polynomial

For a positive integer `n`, specializing both variables of the classical modular polynomial
`Φ_n(X, Y) ∈ ℤ[X][Y]` (`TauCeti.ModularForm.modularPolynomial`) to `X` gives the integer
polynomial `Φ_n(X, X) = aevalAeval X X (modularPolynomial n) ∈ ℤ[X]`. At `X = j(τ)` it is the
product `∏ (j(τ) - j(A τ))` over the cyclic `n`-isogenies `A = (a b; 0 d)`, the primitive
upper-triangular integral matrices of determinant `n` with `0 ≤ b < d`, and it vanishes exactly
when `τ` is fixed by a primitive integral matrix of determinant `n`.

When `n` is not a square this is the polynomial of the classical proof that singular moduli are
algebraic integers: its leading coefficient is `±1`, and its degree is `(1/n) ∑_A max(n, a²)`, at
least `n`. At period `n` the pole of `j(τ)` at `i∞` has order `n` and that of `j(A τ)` has order
`a²`; as `n` is not a square these differ, so the leading term of each factor `j(τ) - j(A τ)` is
that of `j(τ)` or of `j(A τ)`, with a root of unity, up to sign, as its coefficient. Every `j(τ)`
with `j(A τ) = j(τ)` for a primitive integral matrix `A` of determinant `n` is a root of
`Φ_n(X, X)`.

## Main results

* `TauCeti.ModularForm.aeval_j_aevalAeval_X_X_modularPolynomial`: `Φ_n(j(τ), j(τ))` is the
  cyclic-isogeny polynomial of `j` at `τ` evaluated at `j(τ)`.
* `TauCeti.ModularForm.aeval_j_aevalAeval_X_X_modularPolynomial_eq_zero_iff`: `Φ_n(j(τ), j(τ)) = 0`
  exactly when a primitive integral matrix of determinant `n` fixes `τ`.
* `TauCeti.ModularForm.isUnit_leadingCoeff_aevalAeval_X_X_modularPolynomial`: for `n` not a
  square, the leading coefficient of `Φ_n(X, X)` is `±1`.
* `TauCeti.ModularForm.natDegree_aevalAeval_X_X_modularPolynomial_mul` and
  `TauCeti.ModularForm.le_natDegree_aevalAeval_X_X_modularPolynomial`: for `n` not a square,
  `deg Φ_n(X, X) · n = ∑_A max(n, a²)`, so `n ≤ deg Φ_n(X, X)`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, Theorem 11.18(iv) (for `m` not
  a square, `Φ_m(X, X)` has degree greater than one and leading coefficient `±1`) and the proof of
  Theorem 11.1.
* S. Lang, *Elliptic Functions*, 2nd ed., GTM 112, Springer, 1987, Chapter 5, §2.
-/

public section

open Polynomial UpperHalfPlane FixedDetMatrices TauCeti.UpperHalfPlane
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

variable {n : ℕ} [NeZero n]

/-- **The diagonal of the modular polynomial at `j(τ)`**: `Φ_n(j(τ), j(τ))` is the polynomial
`cyclicIsogenyPolynomial n j τ = ∏ (Y - j(A τ))` evaluated at `j(τ)`. -/
theorem aeval_j_aevalAeval_X_X_modularPolynomial (τ : ℍ) :
    aeval (j τ) (aevalAeval (X : ℤ[X]) X (modularPolynomial n)) =
      (cyclicIsogenyPolynomial n j τ).eval (j τ) := by
  rw [← aevalAeval_algHom_apply, aeval_X, aevalAeval_j_modularPolynomial]

/-- **Zeros of the diagonal of the modular polynomial**: `Φ_n(j(τ), j(τ)) = 0` holds if and only
if `τ` is fixed by a primitive integral matrix of determinant `n`. -/
theorem aeval_j_aevalAeval_X_X_modularPolynomial_eq_zero_iff (τ : ℍ) :
    aeval (j τ) (aevalAeval (X : ℤ[X]) X (modularPolynomial n)) = 0 ↔
      ∃ A : FixedDetMatrix (Fin 2) ℤ n,
        TauCeti.IsPrimitive A.val ∧ toGLReal (NeZero.ne (n : ℤ)) A • τ = τ := by
  rw [← aevalAeval_algHom_apply, aeval_X]
  exact aevalAeval_j_modularPolynomial_eq_zero_iff τ τ

/-- `Φ_n(X, X)`, with coefficients mapped to the algebraic integers, takes the value
`Φ_n(j(τ), j(τ))` at `j(τ)`. -/
private theorem aeval_j_map_aevalAeval_X_X_modularPolynomial (τ : ℍ) :
    aeval (j τ) ((aevalAeval (X : ℤ[X]) X (modularPolynomial n)).map
        (algebraMap ℤ (integralClosure ℤ ℂ))) =
      (cyclicIsogenyPolynomial n j τ).eval (j τ) := by
  rw [aeval_map_algebraMap]
  exact aeval_j_aevalAeval_X_X_modularPolynomial τ

/-- **For `n` not a square, the leading coefficient of `Φ_n(X, X)` is `±1`** (Cox,
Theorem 11.18(iv)). -/
theorem isUnit_leadingCoeff_aevalAeval_X_X_modularPolynomial (hn : ¬ IsSquare n) :
    IsUnit (aevalAeval (X : ℤ[X]) X (modularPolynomial n)).leadingCoeff := by
  have h := isUnit_leadingCoeff_of_aeval_j_eq_eval_cyclicIsogenyPolynomial hn
    (aeval_j_map_aevalAeval_X_X_modularPolynomial (n := n))
  rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ _)] at h
  exact (isUnit_map_iff (algebraMap ℤ (integralClosure ℤ ℂ)) _).1 h

/-- **The degree of `Φ_n(X, X)` for `n` not a square**: `deg Φ_n(X, X) · n = ∑_A max(n, a²)`, the
sum over the cyclic `n`-isogenies `A = (a b; 0 d)`. -/
theorem natDegree_aevalAeval_X_X_modularPolynomial_mul (hn : ¬ IsSquare n) :
    (aevalAeval (X : ℤ[X]) X (modularPolynomial n)).natDegree * n =
      ∑ A ∈ primitiveReps (n : ℤ), max n ((A.val 0 0).natAbs ^ 2) := by
  have h := natDegree_mul_eq_sum_of_aeval_j_eq_eval_cyclicIsogenyPolynomial hn
    (aeval_j_map_aevalAeval_X_X_modularPolynomial (n := n))
  rwa [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ _)] at h

/-- **For `n` not a square, `Φ_n(X, X)` has degree at least `n`**, in particular greater than one
(Cox, Theorem 11.18(iv)). -/
theorem le_natDegree_aevalAeval_X_X_modularPolynomial (hn : ¬ IsSquare n) :
    n ≤ (aevalAeval (X : ℤ[X]) X (modularPolynomial n)).natDegree := by
  have hD := diagonal_mem_primitiveReps (a := (n : ℤ)) (d := 1)
    (by exact_mod_cast NeZero.pos n) one_ne_zero isCoprime_one_right (mul_one _)
  have hle := Finset.single_le_sum (f := fun A : FixedDetMatrix (Fin 2) ℤ n ↦
    max n ((A.val 0 0).natAbs ^ 2)) (fun _ _ ↦ Nat.zero_le _) hD
  rw [← natDegree_aevalAeval_X_X_modularPolynomial_mul hn] at hle
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ hle) (NeZero.pos n)
  simp [sq]

end TauCeti.ModularForm
