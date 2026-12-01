/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Module.Eval

/-!
# Hecke operator polynomials

The module-valued Hecke polynomial uses the constant-term convention, with the
operator of index `j` in degree `j`. Unlike the reversed `glnHeckePolynomial`,
it does not require the operators to lie in a coefficient ring.
-/

public section

open Finset

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The constant-term convention for the Hecke polynomial of operators `T`, after
rescaling the variable by `a`. Its degree-`i` coefficient is `(-a)^i * q^(i.choose 2)`
times `T i`, for `i ≤ n`. The polynomial is module-valued: the operators need not commute.
Its evaluation generalizes `New.heckePolyEval` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Unramified/SplitHecke.lean#L371). -/
noncomputable def heckeOperatorPolynomial (n : ℕ) (q a : R) (T : ℕ → M) : PolynomialModule R M :=
  PolynomialModule.ofCoeff R <| Finsupp.onFinset (range (n + 1))
    (fun j ↦ if j ≤ n then ((-a) ^ j * q ^ j.choose 2) • T j else 0) (by simp +contextual)

/-- The weighted operator coefficient, zero beyond the truncation degree. -/
@[simp] theorem coeff_heckeOperatorPolynomial (n : ℕ) (q a : R) (T : ℕ → M) (i : ℕ) :
    (heckeOperatorPolynomial n q a T).coeff i =
      if i ≤ n then ((-a) ^ i * q ^ i.choose 2) • T i else 0 := by
  rw [heckeOperatorPolynomial, PolynomialModule.coeff_ofCoeff, Finsupp.onFinset_apply]

/-- Evaluating at `x` gives the finite Hecke operator sum at the rescaled variable `a * x`. -/
@[simp] theorem eval_heckeOperatorPolynomial (n : ℕ) (q a x : R) (T : ℕ → M) :
    PolynomialModule.eval x (heckeOperatorPolynomial n q a T) =
      ∑ j ∈ range (n + 1), ((-(a * x)) ^ j * q ^ j.choose 2) • T j := by
  have hs : (heckeOperatorPolynomial n q a T).coeff.support ⊆ range (n + 1) := by
    rw [heckeOperatorPolynomial, PolynomialModule.coeff_ofCoeff]
    exact Finsupp.support_onFinset_subset
  rw [PolynomialModule.eval_eq_sum_range _ _ hs]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [coeff_heckeOperatorPolynomial, ite_eq_left (mem_range_succ_iff.mp hj), ← mul_smul]
  congr 1
  rw [← neg_mul, mul_pow]
  ring

/-- Applying a linear map to the coefficients amounts to applying it to every operator. -/
@[simp] theorem map_heckeOperatorPolynomial {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) (q a : R) (T : ℕ → M) :
    PolynomialModule.map R f (heckeOperatorPolynomial n q a T) =
      heckeOperatorPolynomial n q a (fun j ↦ f (T j)) := by
  refine PolynomialModule.coeff_injective (Finsupp.ext fun j ↦ ?_)
  change f ((heckeOperatorPolynomial n q a T).coeff j) = _
  by_cases hj : j ≤ n <;> simp [hj]

/-- Substituting `b * X` multiplies the rescaling parameter by `b`. -/
theorem comp_heckeOperatorPolynomial (n : ℕ) (q a b : R) (T : ℕ → M) :
    PolynomialModule.comp (Polynomial.C b * Polynomial.X) (heckeOperatorPolynomial n q a T) =
      heckeOperatorPolynomial n q (a * b) T := by
  have hsum (c : R) : heckeOperatorPolynomial n q c T =
      ∑ j ∈ range (n + 1), PolynomialModule.single R j (((-c) ^ j * q ^ j.choose 2) • T j) := by
    classical
    refine PolynomialModule.coeff_injective (Finsupp.ext fun j ↦ ?_)
    simp [Finsupp.single_apply]
  rw [hsum a, hsum (a * b), map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [PolynomialModule.comp_single, Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_pow,
    one_mul, PolynomialModule.monomial_smul_single, add_zero, ← mul_smul]
  congr 2
  rw [← neg_mul, mul_pow]
  ring

end TauCeti
