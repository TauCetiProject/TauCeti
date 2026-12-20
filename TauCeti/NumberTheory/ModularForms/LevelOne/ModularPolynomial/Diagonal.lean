/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli

/-!
# The diagonal of the classical modular polynomial

For a positive integer `n`, the diagonal specialization `Φ_n(X, X) ∈ ℤ[X]` of the classical
modular polynomial `TauCeti.ModularForm.modularPolynomial n` is `(modularPolynomial n).eval X`.
At `X = j(τ)` it is the product `∏ (j(τ) - j(A τ))` over the primitive upper-triangular
representatives `A = (a b; 0 d)` of determinant `n`.

If `n` is not a perfect square, the leading coefficient of `Φ_n(X, X)` is `±1`, and
`n · deg Φ_n(X, X) = ∑_A max(n, a²)`, so that `deg Φ_n(X, X) > n`. The leading coefficient is
read off at `i∞`: the leading term of `j(τ) - j(A τ)` is that of `j(τ)` or that of `j(A τ)`, a
root of unity times a power of `q^{1/n}`, according as `a² < n` or `a² > n`; equality is excluded
because `n` is not a square. Consequently, in every commutative ring, a root `x` of
`Φ_n(x, x) = 0` with `n` not a square is integral over `ℤ`. A primitive integral matrix of
determinant `n` fixing a CM point `τ` gives `Φ_n(j(τ), j(τ)) = 0`; this is the integral form of the
argument by which singular moduli are algebraic integers
(`TauCeti.ModularForm.isIntegral_j_of_quadratic`, which runs it over the algebraic integers).

## Main results

* `TauCeti.ModularForm.aeval_j_eval_X_modularPolynomial`: `Φ_n(j(τ), j(τ))` is the value at `j(τ)`
  of the polynomial `∏ (Y - j(A τ))`.
* `TauCeti.ModularForm.isUnit_leadingCoeff_eval_X_modularPolynomial`: for `n` not a square, the
  leading coefficient of `Φ_n(X, X)` is a unit of `ℤ`.
* `TauCeti.ModularForm.mul_natDegree_eval_X_modularPolynomial` and
  `TauCeti.ModularForm.lt_natDegree_eval_X_modularPolynomial`: for `n` not a square, the degree
  of `Φ_n(X, X)` and the bound `n < deg Φ_n(X, X)`.
* `TauCeti.ModularForm.isIntegral_of_aevalAeval_self_modularPolynomial_eq_zero`: for `n` not a
  square, `Φ_n(x, x) = 0` forces `x` to be integral over `ℤ`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, Theorem 11.18(iv) and its
  proof.
-/

public section

open Polynomial UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.ModularForm

open FixedDetMatrices

variable {n : ℕ} [NeZero n]

variable (n) in
/-- `Φ_n(X, X)` at `X = j(τ)` is `∏ (j(τ) - j(A τ))`, the value at `j(τ)` of the polynomial
`cyclicIsogenyPolynomial n j τ = ∏ (Y - j(A τ))`. -/
theorem aeval_j_eval_X_modularPolynomial (τ : ℍ) :
    aeval (j τ) ((modularPolynomial n).eval X) = (cyclicIsogenyPolynomial n j τ).eval (j τ) := by
  rw [aeval_eval_X, aevalAeval_j_modularPolynomial]

/-- **For `n` not a square, `Φ_n(X, X)` has leading coefficient `±1`** (Cox, Theorem 11.18(iv)).
The leading coefficient is a unit of `ℤ`. -/
theorem isUnit_leadingCoeff_eval_X_modularPolynomial (hn : ¬ IsSquare n) :
    IsUnit ((modularPolynomial n).eval X).leadingCoeff := by
  have h := isUnit_leadingCoeff_of_aeval_j_eq_eval_cyclicIsogenyPolynomial hn
    (P := ((modularPolynomial n).eval X).map (algebraMap ℤ (integralClosure ℤ ℂ))) fun τ ↦ by
      rw [aeval_map_algebraMap, aeval_j_eval_X_modularPolynomial]
  have hinj : Function.Injective (algebraMap ℤ (integralClosure ℤ ℂ)) := fun a b hab ↦ by
    simpa using congrArg (algebraMap (integralClosure ℤ ℂ) ℂ) hab
  rw [leadingCoeff_map_of_injective hinj] at h
  exact h.of_map _ _

/-- **The degree of `Φ_n(X, X)` for `n` not a square**: `n · deg Φ_n(X, X)` is the sum of
`max(n, a²)` over the primitive upper-triangular representatives `A = (a b; 0 d)` of determinant
`n`. -/
theorem mul_natDegree_eval_X_modularPolynomial (hn : ¬ IsSquare n) :
    n * ((modularPolynomial n).eval X).natDegree =
      ∑ A ∈ primitiveReps (n : ℤ), max n ((A.val 0 0).natAbs ^ 2) := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℂ).injective_int]
  exact mul_natDegree_of_aeval_j_eq_eval_cyclicIsogenyPolynomial hn fun τ ↦ by
    rw [aeval_map_algebraMap, aeval_j_eval_X_modularPolynomial]

/-- **For `n` not a square, `deg Φ_n(X, X) > n`.** The representatives `(n 0; 0 1)` and
`(1 0; 0 n)` alone contribute `n² + n` to `n · deg Φ_n(X, X)`. -/
theorem lt_natDegree_eval_X_modularPolynomial (hn : ¬ IsSquare n) :
    n < ((modularPolynomial n).eval X).natDegree := by
  classical
  have hpos := NeZero.pos n
  have h1 : n ≠ 1 := fun h ↦ hn (h ▸ ⟨1, (mul_one 1).symm⟩)
  let A₁ : FixedDetMatrix (Fin 2) ℤ n := FixedDetMatrix.diagonal (n : ℤ) 1 (mul_one _)
  let A₂ : FixedDetMatrix (Fin 2) ℤ n := FixedDetMatrix.diagonal 1 (n : ℤ) (one_mul _)
  have hA₁ : A₁ ∈ primitiveReps (n : ℤ) :=
    diagonal_mem_primitiveReps (by exact_mod_cast hpos) one_pos (isCoprime_one_right) _
  have hA₂ : A₂ ∈ primitiveReps (n : ℤ) :=
    diagonal_mem_primitiveReps one_pos (by exact_mod_cast hpos) (isCoprime_one_left) _
  have hne : A₁ ≠ A₂ := fun h ↦ h1 (by
    simpa [A₁, A₂] using congrArg (fun A : FixedDetMatrix (Fin 2) ℤ n ↦ A.val 0 0) h)
  have hle := Finset.sum_le_sum_of_subset (f := fun A : FixedDetMatrix (Fin 2) ℤ n ↦
    max n ((A.val 0 0).natAbs ^ 2)) (Finset.insert_subset hA₁ (Finset.singleton_subset_iff.2 hA₂))
  rw [Finset.sum_pair hne, ← mul_natDegree_eval_X_modularPolynomial hn] at hle
  simp only [A₁, A₂, FixedDetMatrix.val_diagonal, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, Int.natAbs_natCast,
    Int.natAbs_one, one_pow, max_eq_left (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)),
    max_eq_right (Nat.le_self_pow two_ne_zero n)] at hle
  nlinarith

/-- **Diagonal roots of `Φ_n` are algebraic integers.** For `n` not a square, any element `x` of
a commutative ring with `Φ_n(x, x) = 0` is integral over `ℤ`. -/
theorem isIntegral_of_aevalAeval_self_modularPolynomial_eq_zero (hn : ¬ IsSquare n) {R : Type*}
    [CommRing R] {x : R} (hx : aevalAeval x x (modularPolynomial n) = 0) : IsIntegral ℤ x := by
  obtain ⟨u, hu⟩ := isUnit_leadingCoeff_eval_X_modularPolynomial hn
  refine ⟨(modularPolynomial n).eval X * C ↑u⁻¹,
    monic_mul_C_of_leadingCoeff_mul_eq_one (by rw [← hu, Units.mul_inv]), ?_⟩
  rw [← aeval_def, map_mul, aeval_eval_X, hx, zero_mul]

end TauCeti.ModularForm
