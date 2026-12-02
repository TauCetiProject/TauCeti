/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Sending every variable to the same single variable

The `R`-algebra map `R[Xᵢ : i ∈ σ] → R[X]` sending every variable `Xᵢ` to `X` is
`MvPolynomial.aeval fun _ => Polynomial.X`. It is surjective as soon as `σ` is nonempty, as is any
substitution sending some variable to `X`, and following it by `X ↦ X_c` is the renaming that
sends every variable to `X_c`. It preserves
constant coefficients: more generally, after any substitution `Xᵢ ↦ fᵢ` of polynomials in one
variable, the constant coefficient is the value at the constant coefficients of the `fᵢ`. Scaling
the variables, `Tᵢ ↦ aᵢ X`, the coefficient of `X` in the image of `p * Tᵢ` is
`aᵢ * constantCoeff p`.

## Main results

* `MvPolynomial.rename_const_eq_aeval_aeval_X`: renaming every variable to `X_c` factors
  through `R[X]`.
* `MvPolynomial.aeval_surjective_of_eq_X`: a substitution of polynomials in one variable sending
  some variable to `X` is surjective onto `R[X]`.
* `MvPolynomial.aeval_const_X_surjective`: sending every variable to `X` is surjective
  onto `R[X]` when there is at least one variable.
* `MvPolynomial.eval_aeval_const_X`: evaluating `aeval (Function.const σ Polynomial.X) p` at `w`
  equals evaluating `p` at the diagonal point `Function.const σ w`.
* `MvPolynomial.coeff_zero_aeval`: substituting polynomials `fᵢ` in one variable and taking the
  constant coefficient is evaluating at the constant coefficients of the `fᵢ`; in particular
  (`MvPolynomial.coeff_zero_aeval_const_X`), sending every variable to `X` preserves the constant
  coefficient.
* `MvPolynomial.coeff_one_aeval_C_mul_X_mul_X`: the coefficient of `X` after substituting
  `Tᵢ ↦ aᵢ X` in `p * Tᵢ`.
* `MvPolynomial.coeff_aeval_ite_X`: evaluating a multivariate polynomial by sending one variable
  to `Polynomial.X` and all others to `0` extracts the univariate coefficients along that
  variable.
-/

public section

namespace MvPolynomial

open scoped Polynomial

variable {σ R : Type*} [CommSemiring R]

/-- Renaming every variable to `X_c` is the map sending every variable to `X`, followed by
`X ↦ X_c`. -/
theorem rename_const_eq_aeval_aeval_X (c : σ) (p : MvPolynomial σ R) :
    rename (fun _ => c) p =
      Polynomial.aeval (X c) (aeval (fun _ => (Polynomial.X : Polynomial R)) p) := by
  rw [comp_aeval_apply, rename_eq_aeval]
  simp [Function.comp_def]

/-- A substitution `Xᵢ ↦ fᵢ` of polynomials in one variable is surjective onto `R[X]` as soon as
some variable `Xᵢ` is sent to `X`: the polynomial `q(X)` is the image of `q(Xᵢ)`. -/
theorem aeval_surjective_of_eq_X {f : σ → Polynomial R} {i : σ} (hi : f i = Polynomial.X) :
    Function.Surjective (aeval (R := R) f) := fun q =>
  ⟨Polynomial.aeval (X i) q, by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, hi, Polynomial.aeval_X_left_apply]⟩

variable (σ R) in
/-- Sending every variable to `X` is surjective onto `R[X]` when there is at least one
variable. -/
theorem aeval_const_X_surjective [Nonempty σ] :
    Function.Surjective (aeval (R := R) fun _ : σ => (Polynomial.X : Polynomial R)) :=
  aeval_surjective_of_eq_X (i := Classical.arbitrary σ) rfl

/-- Evaluating the diagonal specialization `aeval (Function.const σ Polynomial.X) p` at `w` equals
evaluating `p` at the constant tuple `Function.const σ w`. -/
@[simp]
theorem eval_aeval_const_X (w : R) (p : MvPolynomial σ R) :
    (aeval (Function.const σ (Polynomial.X : Polynomial R)) p).eval w =
      eval (Function.const σ w) p := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
  simp [← Function.const_def]

/-- Substituting polynomials `fᵢ` in one variable for the variables `Xᵢ`, the constant coefficient
of the image of `p` is the value of `p` at the constant coefficients of the `fᵢ`. -/
theorem coeff_zero_aeval (f : σ → Polynomial R) (p : MvPolynomial σ R) :
    (aeval f p).coeff 0 = eval (fun i => (f i).coeff 0) p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
  simp [Polynomial.coeff_zero_eq_eval_zero]

/-- Sending every variable to `X`, the constant coefficient of the image of `p` is the constant
coefficient of `p`. -/
theorem coeff_zero_aeval_const_X (p : MvPolynomial σ R) :
    (aeval (fun _ : σ => (Polynomial.X : Polynomial R)) p).coeff 0 = constantCoeff p := by
  simp [coeff_zero_aeval, ← eval_zero']

/-- For the substitution `Tᵢ ↦ aᵢ X` of `R[Tᵢ : i ∈ σ]` into `R[X]`, the coefficient of `X` in
the image of `p * Tᵢ` is `aᵢ` times the constant coefficient of `p`. -/
theorem coeff_one_aeval_C_mul_X_mul_X (a : σ → R) (p : MvPolynomial σ R) (i : σ) :
    (aeval (fun j ↦ Polynomial.C (a j) * Polynomial.X) (p * X i)).coeff 1 =
      constantCoeff p * a i := by
  -- the constant coefficient of the image of `p` is `p` evaluated at `0`
  have h0 : (aeval (fun j ↦ Polynomial.C (a j) * Polynomial.X) p).coeff 0 = constantCoeff p := by
    simp [coeff_zero_aeval, ← eval_zero']
  -- `X i ↦ C (a i) * X`, and the coefficient of `X` in `q * C (a i) * X` is `q.coeff 0 * a i`
  simp [← mul_assoc, h0]

/-- Evaluating an `MvPolynomial` by sending `j₀` to `Polynomial.X` and all other variables to `0`
yields a univariate polynomial whose `X ^ k` coefficient is `P.coeff (Finsupp.single j₀ k)`. -/
@[simp]
theorem coeff_aeval_ite_X {A : Type*} [CommSemiring A] [DecidableEq σ]
    (j₀ : σ) (P : MvPolynomial σ A) (k : ℕ) :
    (aeval (fun j : σ ↦ if j = j₀ then (Polynomial.X : A[X]) else 0) P).coeff k =
      P.coeff (Finsupp.single j₀ k) := by
  let f : Unit → σ := fun _ ↦ j₀
  have hf : Function.Injective f := fun _ _ _ ↦ rfl
  have haeval : aeval (fun j : σ ↦ if j = j₀ then (Polynomial.X : A[X]) else 0) =
      (uniqueAlgEquiv A Unit).toAlgHom.comp (killCompl hf) := by
    refine algHom_ext fun j ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      simp [f, killCompl]
    · simp [hj, killCompl, f]
  rw [haeval, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coeff_uniqueAlgEquiv, coeff_killCompl]
  simp [f]

end MvPolynomial
