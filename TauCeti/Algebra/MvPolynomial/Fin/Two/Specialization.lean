/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots

/-!
# Specializations of polynomials in two variables

Substituting a constant for one variable of `P ∈ R[X₀, X₁]` and the polynomial variable for the
other gives a polynomial in one variable: `P(a, ·) = P(C a, X)` and `P(·, b) = P(X, C b)`. This
file records that these specializations evaluate to the values of `P`.

## Main results

* `MvPolynomial.eval_aeval_C_X`: `P(C a, X)` evaluated at `b` is `P(a, b)`.
* `MvPolynomial.eval_aeval_X_C`: `P(X, C b)` evaluated at `a` is `P(a, b)`.
* `MvPolynomial.mul_aeval_eq_of_eval_mul_eval_eq` lifts an identity at natural shifts of the
  second coordinate to a polynomial identity involving a fixed specialization.
-/

public section

namespace MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- The specialization `P(a, ·)` of a polynomial in two variables, evaluated at `b`, is
`P(a, b)`. -/
@[simp] theorem eval_aeval_C_X (a b : R) (P : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.C a, Polynomial.X] P).eval b = eval ![a, b] P := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, ← aeval_eq_eval]
  refine congrArg (fun v ↦ aeval v P) (_root_.funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- The specialization `P(·, b)` of a polynomial in two variables, evaluated at `a`, is
`P(a, b)`. -/
@[simp] theorem eval_aeval_X_C (a b : R) (P : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.X, Polynomial.C b] P).eval a = eval ![a, b] P := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, ← aeval_eq_eval]
  refine congrArg (fun v ↦ aeval v P) (_root_.funext fun i ↦ ?_)
  fin_cases i <;> simp

variable {K : Type*} [CommRing K] [IsDomain K]

/-- Over an integral domain of characteristic zero: if `f(a, b + i) g(a, b) = f(a, b) g(a, b + i)`
for all `a, b` and `i : ℕ`, then `f(n, k) g(n, m) = f(n, m) g(n, k)` as polynomials
for every `m`. -/
theorem mul_aeval_eq_of_eval_mul_eval_eq [CharZero K] {f g : MvPolynomial (Fin 2) K}
    (h : ∀ (i : ℕ) (a b : K),
      eval ![a, b + i] f * eval ![a, b] g = eval ![a, b] f * eval ![a, b + i] g) (m : K) :
    f * (aeval ![Polynomial.X, Polynomial.C m] g).toMvPolynomial (0 : Fin 2) =
      (aeval ![Polynomial.X, Polynomial.C m] f).toMvPolynomial (0 : Fin 2) * g := by
  refine MvPolynomial.funext fun y ↦ ?_
  -- `U(k) = f(y₀, k) g(y₀, m) - f(y₀, m) g(y₀, k)` vanishes at `m + i` for every `i : ℕ`
  have hU : aeval ![Polynomial.C (y 0), Polynomial.X] f * Polynomial.C (eval ![y 0, m] g) -
      Polynomial.C (eval ![y 0, m] f) * aeval ![Polynomial.C (y 0), Polynomial.X] g = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
      (fun _ _ hij ↦ Nat.cast_injective (add_left_cancel hij) : Function.Injective
        fun i : ℕ ↦ m + i) fun i ↦ by
      simp [Polynomial.IsRoot, eval_aeval_C_X, h i (y 0) m]
  have hy := congrArg (Polynomial.eval (y 1)) hU
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_aeval_C_X,
    Polynomial.eval_zero, sub_eq_zero] at hy
  have hpt : y = ![y 0, y 1] := by ext i; fin_cases i <;> simp
  rw [← hpt] at hy
  rw [map_mul, map_mul, eval_toMvPolynomial, eval_toMvPolynomial, eval_aeval_X_C, eval_aeval_X_C,
    hy]

end MvPolynomial
