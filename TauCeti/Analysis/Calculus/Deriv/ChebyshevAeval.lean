/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives of polynomials along a curve in a noncommutative algebra

Let `c` be a differentiable curve in a normed algebra `A` that need not be commutative, such as an
algebra of matrices. The derivative of `p(c)` for a polynomial `p` is not `p'(c) c'` but a sum of
terms with `c'` inserted in the middle of a product. Two cases have a closed form.

* For the rescaled Chebyshev polynomials of the second kind,
  `(Sₖ₊₁(c))' = ∑ Sᵢ(c) c' Sⱼ(c)`, the sum over `i + j = k`
  (`HasDerivAt.aeval_chebyshevS_succ`). This is the identity
  `(Sₖ₊₁(x) - Sₖ₊₁(y)) / (x - y) = ∑ Sᵢ(x) Sⱼ(y)` with `x` and `y` acting on the two sides of `c'`.
* After a continuous linear map `τ` with `τ (a b) = τ (b a)`, such as a matrix trace, the terms can
  be reordered and `(τ (p(c)))' = τ (p'(c) c')` (`HasDerivAt.map_aeval_of_map_mul_comm`).
-/

public section

open Finset Polynomial
open Polynomial.Chebyshev (S S_add_one S_add_two)

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  {c : 𝕜 → A} {c' : A} {t : 𝕜}

/-- **The noncommutative derivative of the rescaled Chebyshev polynomials of the second kind.**
Along a differentiable curve `c` in a normed algebra, the derivative of `Sₖ₊₁(c)` is the sum of
`Sᵢ(c) c' Sⱼ(c)` over `i + j = k`. -/
theorem HasDerivAt.aeval_chebyshevS_succ (hc : HasDerivAt c c' t) (k : ℕ) :
    HasDerivAt (fun s ↦ aeval (c s) (S 𝕜 (k + 1 : ℕ)))
      (∑ p ∈ antidiagonal k, aeval (c t) (S 𝕜 p.1) * c' * aeval (c t) (S 𝕜 p.2)) t := by
  have hrec (a : A) (m : ℕ) : aeval a (S 𝕜 (m + 2 : ℕ)) =
      a * aeval a (S 𝕜 (m + 1 : ℕ)) - aeval a (S 𝕜 m) := by
    push_cast
    rw [S_add_two, map_sub, map_mul, aeval_X]
  induction k using Nat.twoStepInduction with
  | zero => simpa using hc
  | one =>
    have h := (hc.mul hc).sub_const 1
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simpa using hrec (c s) 0)
    simp [Nat.antidiagonal_succ]
  | more k ih₀ ih₁ =>
    refine (((hc.mul ih₁).sub ih₀).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s ↦ hrec (c s) (k + 1))
    simp only [Nat.sum_antidiagonal_succ, hrec, zero_add, Nat.cast_zero, Nat.cast_one,
      Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_one, map_one, aeval_X, one_mul,
      sub_mul, sum_sub_distrib, mul_add, mul_sum, mul_assoc]
    abel

/-- **The derivative of a tracial functional of a polynomial.** Let `τ` be a continuous linear map
on a normed algebra with `τ (a b) = τ (b a)`, such as a matrix trace. Along a differentiable curve
`c`, the derivative of `τ (p(c))` is `τ (p'(c) c')`, as if the algebra were commutative. -/
theorem HasDerivAt.map_aeval_of_map_mul_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hc : HasDerivAt c c' t) (τ : A →L[𝕜] F) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (p : 𝕜[X]) :
    HasDerivAt (fun s ↦ τ (aeval (c s) p)) (τ (aeval (c t) (derivative p) * c')) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.fun_add hq
  | monomial n a =>
    have h := (τ.hasFDerivAt.comp_hasDerivAt t (hc.fun_pow' n)).const_smul a
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    · have hterm (i : ℕ) (hi : i ∈ range n) :
          τ (c t ^ (n.pred - i) * c' * c t ^ i) = τ (c t ^ (n - 1) * c') := by
        rw [hτ, ← mul_assoc, ← pow_add, Nat.pred_eq_sub_one]
        congr 3
        have := mem_range.1 hi
        omega
      rw [map_sum, sum_congr rfl hterm, sum_const, card_range, derivative_monomial,
        aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, map_smul, mul_smul,
        Nat.cast_smul_eq_nsmul]
    · simp [aeval_monomial, ← Algebra.smul_def]
