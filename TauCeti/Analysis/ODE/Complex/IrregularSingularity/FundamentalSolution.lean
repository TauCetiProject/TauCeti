/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Matrix.Mul

/-!
# The exponential part of the formal fundamental solution

Let `diag(Λ₁, …, Λₙ)` be a diagonal normal form of Poincaré rank `r`, with polynomials `Λⱼ` of
degree at most `r` and coefficients in a commutative Banach `ℂ`-algebra `B`. The formal
fundamental solution of the system `z^(r+1) Y′ = A(z) Y` is `T z^L exp Q`, where `T` is the
normal-form gauge, `L = diag((Λⱼ)_r)` is the exponent of formal monodromy and
`Q = diag(qⱼ)`, `qⱼ = −∑_{k<r} (Λⱼ)_k z^(k−r) / (r − k)`, is the exponential part
(Loday-Richaud, Theorem 3.3.1).

In the logarithmic coordinate `z = exp ζ` the factor `z^L exp Q` is the entire function
`TauCeti.formalExponential r Λ ζ`, the diagonal matrix with entries `exp(φⱼ(ζ))`, where
`φⱼ = TauCeti.formalExponent r (Λ j)` is
`φⱼ(ζ) = ζ (Λⱼ)_r − ∑_{k<r} (Λⱼ)_k exp(−(r − k) ζ) / (r − k)`;
no branch of `log z` is needed. Its derivative is
`dφⱼ/dζ = (Λⱼ)_r + ∑_{k<r} (Λⱼ)_k exp(−(r − k) ζ) = exp(−r ζ) Λⱼ(exp ζ)`, so `E = z^L exp Q`
solves the normal-form system `dE/dζ = exp(−r ζ) Λ(exp ζ) E`. Consequently a matrix `F` solves
the gauge equation `dF/dζ = exp(−r ζ) (A F − F Λ(exp ζ))` exactly when `F E` solves the system
`dW/dζ = exp(−r ζ) A W`. This is the step that turns sectorial solutions of the gauge equation,
which are asymptotic to `T`, into actual solutions of the system. Turning once around the origin
multiplies `E` on the right by the formal monodromy `exp(2πi L)`.

## Main definitions

* `TauCeti.formalExponent r p ζ`: the exponent `ζ p_r − ∑_{k<r} p_k exp(−(r − k) ζ) / (r − k)`
  attached to a polynomial `p` with coefficients in `B`.
* `TauCeti.formalExponential r Λ ζ`: the diagonal matrix `z^L exp Q` with entries
  `exp (formalExponent r (Λ j) ζ)`.

## Main results

* `TauCeti.hasDerivAt_formalExponent`: for `deg p ≤ r`, the derivative of the exponent is
  `exp(−r ζ) p(exp ζ)`.
* `TauCeti.hasDerivAt_formalExponential`: `z^L exp Q` solves the normal-form system.
* `TauCeti.hasDerivAt_mul_formalExponential_iff`: `F` solves the gauge equation at `ζ` exactly when
  `F z^L exp Q` solves the system at `ζ`.
* `TauCeti.isUnit_formalExponential`, `TauCeti.formalExponential_neg_mul_formalExponential`:
  `z^L exp Q` is invertible, with inverse attached to `−Λ`.
* `TauCeti.formalExponential_add_int_mul_two_pi_I`: `n` turns around the origin multiply
  `z^L exp Q` on the right by `exp(2πi n L)`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016. Theorem 3.3.1, p. 72.
-/

public noncomputable section

namespace TauCeti

open Complex Matrix NormedSpace Polynomial
open scoped Real

section Exponent

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The exponent attached to a polynomial `p` with coefficients in `B` at Poincaré rank `r`, in the
logarithmic coordinate `z = exp ζ`: `ζ p_r − ∑_{k<r} p_k exp(−(r − k) ζ) / (r − k)`, that is
`p_r log z + q(z)` with `q(z) = −∑_{k<r} p_k z^(k−r) / (r − k)`. For `deg p ≤ r` its derivative is
`exp(−r ζ) p(exp ζ)` (`TauCeti.hasDerivAt_formalExponent`). -/
def formalExponent (r : ℕ) (p : B[X]) (ζ : ℂ) : B :=
  ζ • p.coeff r - ∑ k ∈ Finset.range r, (cexp (-((r - k : ℕ) * ζ)) / (r - k : ℕ)) • p.coeff k

/-- The defining formula of `TauCeti.formalExponent`. -/
theorem formalExponent_def (r : ℕ) (p : B[X]) (ζ : ℂ) :
    formalExponent r p ζ =
      ζ • p.coeff r - ∑ k ∈ Finset.range r, (cexp (-((r - k : ℕ) * ζ)) / (r - k : ℕ)) • p.coeff k :=
  (rfl)

/-- At Poincaré rank `0` the exponent is `ζ p₀`, the logarithm of `z^(p₀)`. -/
@[simp]
theorem formalExponent_zero (p : B[X]) (ζ : ℂ) : formalExponent 0 p ζ = ζ • p.coeff 0 := by
  simp [formalExponent_def]

/-- The exponent is additive in the polynomial. -/
@[simp]
theorem formalExponent_add (r : ℕ) (p q : B[X]) (ζ : ℂ) :
    formalExponent r (p + q) ζ = formalExponent r p ζ + formalExponent r q ζ := by
  simp only [formalExponent_def, coeff_add, smul_add, Finset.sum_add_distrib]
  abel

/-- The exponent of `-p` is the negative of the exponent of `p`. -/
@[simp]
theorem formalExponent_neg (r : ℕ) (p : B[X]) (ζ : ℂ) :
    formalExponent r (-p) ζ = -formalExponent r p ζ := by
  simp only [formalExponent_def, coeff_neg, smul_neg, Finset.sum_neg_distrib]
  abel

/-- The exponent of `p - q` is the difference of the exponents; for `p = Λᵢ` and `q = Λⱼ` it is the
exponent of the quotient `Eᵢᵢ / Eⱼⱼ` of two diagonal entries of `z^L exp Q`. -/
@[simp]
theorem formalExponent_sub (r : ℕ) (p q : B[X]) (ζ : ℂ) :
    formalExponent r (p - q) ζ = formalExponent r p ζ - formalExponent r q ζ := by
  simp only [sub_eq_add_neg, formalExponent_add, formalExponent_neg]

/-- Turning `n` times around the origin, `ζ ↦ ζ + 2πi n`, adds `2πi n p_r` to the exponent: the
exponential part `q` is single-valued and only `p_r log z` changes. -/
theorem formalExponent_add_int_mul_two_pi_I (r : ℕ) (p : B[X]) (ζ : ℂ) (n : ℤ) :
    formalExponent r p (ζ + n * (2 * π * I)) =
      formalExponent r p ζ + (n * (2 * π * I)) • p.coeff r := by
  have h (k : ℕ) : cexp (-(k * (ζ + n * (2 * π * I)))) = cexp (-(k * ζ)) := by
    rw [show -(k * (ζ + n * (2 * π * I))) = -(k * ζ) + ((-(k * n) : ℤ) * (2 * π * I)) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [formalExponent_def, h, add_smul]
  abel

/-- The sum `p_r + ∑_{k<r} exp(−(r − k) ζ) p_k` is `exp(−r ζ) p(exp ζ)` when `deg p ≤ r`. -/
private lemma coeff_add_sum_cexp_eq (r : ℕ) {p : B[X]} (hp : p.natDegree ≤ r) (ζ : ℂ) :
    p.coeff r + ∑ k ∈ Finset.range r, cexp (-((r - k : ℕ) * ζ)) • p.coeff k =
      cexp (-(r * ζ)) • p.eval (algebraMap ℂ B (cexp ζ)) := by
  have hterm (k : ℕ) (hk : k ≤ r) :
      cexp (-(r * ζ)) • (p.coeff k * algebraMap ℂ B (cexp ζ) ^ k) =
        cexp (-((r - k : ℕ) * ζ)) • p.coeff k := by
    rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, ← exp_natCast_mul, ← exp_add]
    congr 2
    push_cast [Nat.cast_sub hk]
    ring
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.smul_sum, Finset.sum_range_succ,
    hterm r le_rfl, Nat.sub_self, Nat.cast_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul,
    add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦
    (hterm k (Finset.mem_range.1 hk).le).symm)

end Exponent

section Derivative

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- **The derivative of the exponent.** For `deg p ≤ r`,
`d/dζ formalExponent r p ζ = exp(−r ζ) p(exp ζ)`: the logarithmic derivative of
`z^(p_r) exp q(z)` with respect to `log z` is `z^(−r) p(z)`. -/
theorem hasDerivAt_formalExponent {r : ℕ} {p : B[X]} (hp : p.natDegree ≤ r) (ζ : ℂ) :
    HasDerivAt (formalExponent r p) (cexp (-(r * ζ)) • p.eval (algebraMap ℂ B (cexp ζ))) ζ := by
  have hsum : ∀ k ∈ Finset.range r,
      HasDerivAt (fun ξ ↦ (cexp (-((r - k : ℕ) * ξ)) / (r - k : ℕ)) • p.coeff k)
        (-(cexp (-((r - k : ℕ) * ζ)) • p.coeff k)) ζ := by
    intro k hk
    have hkr : ((r - k : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt (Finset.mem_range.1 hk)).ne'
    convert ((((hasDerivAt_id' ζ).const_mul ((r - k : ℕ) : ℂ)).fun_neg.cexp).div_const
      ((r - k : ℕ) : ℂ)).smul_const (p.coeff k) using 1
    rw [mul_one, mul_neg, neg_div, mul_div_cancel_right₀ _ hkr, neg_smul]
  rw [show formalExponent r p = _ from funext (formalExponent_def r p),
    ← coeff_add_sum_cexp_eq r hp]
  convert ((hasDerivAt_id' ζ).smul_const (p.coeff r)).fun_sub (HasDerivAt.fun_sum hsum) using 1
  rw [one_smul, Finset.sum_neg_distrib, sub_neg_eq_add]

end Derivative

section Matrix

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {ι : Type*} [DecidableEq ι]

/-- The factor `z^L exp Q` of the formal fundamental solution `T z^L exp Q` of a system with
diagonal normal form `diag(Λ₁, …, Λₙ)` of Poincaré rank `r`, in the logarithmic coordinate
`z = exp ζ`: the diagonal matrix with entries `exp (formalExponent r (Λ j) ζ)`, that is
`exp(ζ (Λⱼ)_r − ∑_{k<r} (Λⱼ)_k exp(−(r − k) ζ) / (r − k))`. -/
def formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) : Matrix ι ι B :=
  diagonal fun j ↦ exp (formalExponent r (Λ j) ζ)

/-- The defining formula of `TauCeti.formalExponential`. -/
theorem formalExponential_def (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r Λ ζ = diagonal fun j ↦ exp (formalExponent r (Λ j) ζ) :=
  (rfl)

/-- The diagonal entries of `z^L exp Q`. -/
@[simp]
theorem formalExponential_apply_self (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) (j : ι) :
    formalExponential r Λ ζ j j = exp (formalExponent r (Λ j) ζ) := by
  simp [formalExponential_def]

/-- The off-diagonal entries of `z^L exp Q` vanish. -/
@[simp]
theorem formalExponential_apply_of_ne (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) {i j : ι} (h : i ≠ j) :
    formalExponential r Λ ζ i j = 0 := by
  simp [formalExponential_def, h]

variable [Fintype ι] [CompleteSpace B]

/-- The inverse of `z^L exp Q` is the factor attached to `−Λ`. -/
theorem formalExponential_neg_mul_formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r (-Λ) ζ * formalExponential r Λ ζ = 1 := by
  -- `NormedSpace.exp_add_of_commute` is stated for `ℚ`-algebras; restrict the scalars from `ℂ`
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  simp only [formalExponential_def, diagonal_mul_diagonal, Pi.neg_apply, formalExponent_neg,
    ← exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
    NormedSpace.exp_zero, diagonal_one]

/-- The inverse of `z^L exp Q` is the factor attached to `−Λ`. -/
theorem formalExponential_mul_formalExponential_neg (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r Λ ζ * formalExponential r (-Λ) ζ = 1 := by
  simpa using formalExponential_neg_mul_formalExponential r (-Λ) ζ

/-- The factor `z^L exp Q` is invertible at every point. -/
theorem isUnit_formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    IsUnit (formalExponential r Λ ζ) :=
  ⟨⟨_, _, formalExponential_mul_formalExponential_neg r Λ ζ,
    formalExponential_neg_mul_formalExponential r Λ ζ⟩, rfl⟩

end Matrix

section CommMatrix

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entry `exp (formalExponent r p ζ)` of `z^L exp Q` solves the scalar normal-form equation
`dy/dζ = exp(−r ζ) p(exp ζ) y`. -/
private lemma hasDerivAt_exp_formalExponent {r : ℕ} {p : B[X]} (hp : p.natDegree ≤ r) (ζ : ℂ) :
    HasDerivAt (fun ξ ↦ exp (formalExponent r p ξ))
      (cexp (-(r * ζ)) • (p.eval (algebraMap ℂ B (cexp ζ)) * exp (formalExponent r p ζ))) ζ := by
  convert HasFDerivAt.comp_hasDerivAt ζ (hasFDerivAt_exp (𝕂 := ℂ))
    (hasDerivAt_formalExponent hp ζ) using 1
  · rfl
  · simp [mul_comm]

/-- **Formal monodromy.** Turning `n` times around the origin multiplies `z^L exp Q` on the
right by `exp(2πi n L)`, with `L = diag((Λⱼ)_r)`. -/
theorem formalExponential_add_int_mul_two_pi_I (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) (n : ℤ) :
    formalExponential r Λ (ζ + n * (2 * π * I)) =
      formalExponential r Λ ζ * diagonal fun j ↦ exp ((n * (2 * π * I)) • (Λ j).coeff r) := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  simp only [formalExponential_def, diagonal_mul_diagonal, formalExponent_add_int_mul_two_pi_I,
    NormedSpace.exp_add]

/-- **The exponential part solves the normal-form system.** If every `Λⱼ` has degree at most `r`,
then `E = z^L exp Q` satisfies `dE/dζ = exp(−r ζ) Λ(exp ζ) E`, entrywise. -/
theorem hasDerivAt_formalExponential {r : ℕ} {Λ : ι → B[X]} (hΛ : ∀ j, (Λ j).natDegree ≤ r)
    (ζ : ℂ) (i j : ι) :
    HasDerivAt (fun ξ ↦ formalExponential r Λ ξ i j)
      ((cexp (-(r * ζ)) • ((diagonal fun k ↦ (Λ k).eval (algebraMap ℂ B (cexp ζ))) *
        formalExponential r Λ ζ)) i j) ζ := by
  rcases eq_or_ne i j with rfl | h
  · simpa [formalExponential_def] using hasDerivAt_exp_formalExponent (hΛ i) ζ
  · simpa [formalExponential_apply_of_ne _ _ _ h, formalExponential_def, h] using
      hasDerivAt_const ζ (0 : B)

/-- **The actual fundamental solution.** Let every `Λⱼ` have degree at most `r` and let
`E = z^L exp Q`. A matrix function `F` solves the gauge equation
`dF/dζ = exp(−r ζ) (M F − F Λ(exp ζ))` at `ζ` exactly when `F E` solves the system
`dW/dζ = exp(−r ζ) M W` at `ζ`, entrywise. With `M = A(exp ζ)` this turns a solution of the
gauge equation into a solution `F z^L exp Q` of `z^(r+1) Y′ = A(z) Y`, and back. -/
theorem hasDerivAt_mul_formalExponential_iff {r : ℕ} {Λ : ι → B[X]}
    (hΛ : ∀ j, (Λ j).natDegree ≤ r) {F : ℂ → Matrix ι ι B} {M : Matrix ι ι B} {ζ : ℂ} :
    (∀ i j, HasDerivAt (fun ξ ↦ (F ξ * formalExponential r Λ ξ) i j)
      ((cexp (-(r * ζ)) • (M * (F ζ * formalExponential r Λ ζ))) i j) ζ) ↔
    ∀ i j, HasDerivAt (fun ξ ↦ F ξ i j)
      ((cexp (-(r * ζ)) • (M * F ζ - F ζ * diagonal fun k ↦ (Λ k).eval (algebraMap ℂ B (cexp ζ))))
        i j) ζ := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have hW (i j : ι) (ξ : ℂ) :
      (F ξ * formalExponential r Λ ξ) i j = F ξ i j * exp (formalExponent r (Λ j) ξ) := by
    simp [formalExponential_def]
  have hMW (i j : ι) : (cexp (-(r * ζ)) • (M * (F ζ * formalExponential r Λ ζ))) i j =
      cexp (-(r * ζ)) • ((M * F ζ) i j * exp (formalExponent r (Λ j) ζ)) := by
    simp [formalExponential_def, ← Matrix.mul_assoc]
  have hgauge (i j : ι) : (cexp (-(r * ζ)) • (M * F ζ -
      F ζ * diagonal fun k ↦ (Λ k).eval (algebraMap ℂ B (cexp ζ)))) i j =
      cexp (-(r * ζ)) • ((M * F ζ) i j - F ζ i j * (Λ j).eval (algebraMap ℂ B (cexp ζ))) := by
    simp
  simp only [hW, hMW, hgauge]
  refine forall₂_congr fun i j ↦ ⟨fun hFE ↦ ?_, fun hF ↦ ?_⟩
  · -- `F_ij = (F E)_ij · exp(−φⱼ)`
    have hinv := hasDerivAt_exp_formalExponent (p := -Λ j) (by simpa using hΛ j) ζ
    simp only [formalExponent_neg, eval_neg] at hinv
    have hfun : (fun ξ ↦ F ξ i j) = fun ξ ↦
        F ξ i j * exp (formalExponent r (Λ j) ξ) * exp (-formalExponent r (Λ j) ξ) := by
      ext ξ
      rw [mul_assoc, ← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero, mul_one]
    rw [hfun]
    convert hFE.mul hinv using 1
    have h1 : exp (formalExponent r (Λ j) ζ) * exp (-formalExponent r (Λ j) ζ) = 1 := by
      rw [← NormedSpace.exp_add, add_neg_cancel, NormedSpace.exp_zero]
    simp only [Algebra.smul_def]
    linear_combination (-(algebraMap ℂ B (cexp (-(r * ζ))) *
      ((M * F ζ) i j - F ζ i j * (Λ j).eval (algebraMap ℂ B (cexp ζ))))) * h1
  · convert hF.mul (hasDerivAt_exp_formalExponent (hΛ j) ζ) using 1
    simp only [Algebra.smul_def]
    ring

end CommMatrix

end TauCeti
