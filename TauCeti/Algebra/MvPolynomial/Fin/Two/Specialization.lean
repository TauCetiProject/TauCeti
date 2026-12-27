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
import Mathlib.Data.Fin.Tuple.Reflection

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

## References

The evaluation lemmas `MvPolynomial.eval_aeval_C_X` and `MvPolynomial.eval_aeval_X_C` are adapted
from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/Hypergeometric/ShiftInvariant.lean`.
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
  -- Compare the two sides on the grid of the points whose coordinates lie in `m + ℕ`.
  refine funext_set (fun _ ↦ Set.range fun i : ℕ ↦ m + (i : K))
    (fun _ ↦ Set.infinite_range_of_injective fun _ _ hij ↦ Nat.cast_injective (add_left_cancel hij))
    fun y hy ↦ ?_
  obtain ⟨i, hi : m + (i : K) = y 1⟩ := hy 1 (Set.mem_univ _)
  have hpt : ![y 0, m + (i : K)] = y := by
    rw [hi]
    exact FinVec.etaExpand_eq y
  simpa [eval_toMvPolynomial, hpt] using h i (y 0) m

end MvPolynomial
