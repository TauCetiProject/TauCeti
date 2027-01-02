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
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The exponential part of the formal fundamental solution

Let `diag(Λ₁, …, Λₙ)` be a diagonal normal form of Poincaré rank `r`, with polynomials `Λⱼ` of
degree at most `r` and coefficients in a commutative Banach `ℂ`-algebra `B`. The formal
fundamental solution of the system `z^(r+1) Y′ = A(z) Y` is `T z^L exp Q`, where `T` is the
normal-form gauge, `L = diag((Λⱼ)_r)` is the exponent of formal monodromy and
`Q = diag(qⱼ)` with `qⱼ = −∑_{k<r} (Λⱼ)_k z^(k−r) / (r − k)` (Loday-Richaud, Theorem 3.3.1).

In the logarithmic coordinate `z = exp ζ` the exponential part `z^L exp Q` is the entire function
`TauCeti.formalExponential r Λ ζ`, the diagonal matrix with entries `exp(φⱼ(ζ))`, where
`φⱼ = TauCeti.irregularExponent r (Λ j)` is
`φⱼ(ζ) = ζ (Λⱼ)_r − ∑_{k<r} (Λⱼ)_k exp(−(r − k) ζ) / (r − k)`;
no branch of `log z` is needed. Its derivative is
`dφⱼ/dζ = (Λⱼ)_r + ∑_{k<r} (Λⱼ)_k exp(−(r − k) ζ) = exp(−r ζ) Λⱼ(exp ζ)`, so `E = z^L exp Q`
solves the normal-form system `dE/dζ = exp(−r ζ) Λ(exp ζ) E`. Consequently a matrix `F` solves
the gauge equation `dF/dζ = exp(−r ζ) (A F − F Λ(exp ζ))` exactly when `F E` solves the system
`dW/dζ = exp(−r ζ) A W`. This is the step that turns sectorial solutions of the gauge equation,
which are asymptotic to `T`, into actual solutions of the system. Turning once around the origin
multiplies `E` on the right by the formal monodromy `exp(2πi L)`.

## Main definitions

* `TauCeti.irregularExponent r p ζ`: the exponent `ζ p_r − ∑_{k<r} p_k exp(−(r − k) ζ) / (r − k)`
  attached to a polynomial `p` with coefficients in `B`.
* `TauCeti.formalExponential r Λ ζ`: the diagonal matrix `z^L exp Q` with entries
  `exp (irregularExponent r (Λ j) ζ)`.

## Main results

* `TauCeti.hasDerivAt_irregularExponent`: for `deg p ≤ r`, the derivative of the exponent is
  `exp(−r ζ) p(exp ζ)`.
* `TauCeti.hasDerivAt_formalExponential`: `z^L exp Q` solves the normal-form system.
* `TauCeti.hasDerivAt_mul_formalExponential_iff`: `F` solves the gauge equation at `ζ` exactly when
  `F z^L exp Q` solves the system at `ζ`.
* `TauCeti.isUnit_formalExponential`, `TauCeti.inv_formalExponential`: `z^L exp Q` is invertible,
  with inverse attached to `−Λ`.
* `TauCeti.formalExponential_add_int_mul_two_pi_mul_I`: `n` turns around the origin multiply
  `z^L exp Q` on the right by `exp(2πi n L)`.
* `TauCeti.differentiableOn_irregularExponent`,
  `TauCeti.differentiableOn_formalExponential_apply`: both are holomorphic in a parameter `u` when
  the coefficients of the polynomials are.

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
`exp(−r ζ) p(exp ζ)` (`TauCeti.hasDerivAt_irregularExponent`). -/
def irregularExponent (r : ℕ) (p : B[X]) (ζ : ℂ) : B :=
  ζ • p.coeff r - ∑ k ∈ Finset.range r, (cexp (-((r - k : ℕ) * ζ)) / (r - k : ℕ)) • p.coeff k

/-- The defining formula of `TauCeti.irregularExponent`. -/
theorem irregularExponent_def (r : ℕ) (p : B[X]) (ζ : ℂ) :
    irregularExponent r p ζ =
      ζ • p.coeff r - ∑ k ∈ Finset.range r, (cexp (-((r - k : ℕ) * ζ)) / (r - k : ℕ)) • p.coeff k :=
  (rfl)

/-- At Poincaré rank `0` the exponent is `ζ p₀`, the logarithm of `z^(p₀)`. -/
@[simp]
theorem irregularExponent_zero_left (p : B[X]) (ζ : ℂ) :
    irregularExponent 0 p ζ = ζ • p.coeff 0 := by
  simp [irregularExponent_def]

/-- The exponent of the zero polynomial is zero. -/
@[simp]
theorem irregularExponent_zero_right (r : ℕ) (ζ : ℂ) :
    irregularExponent r (0 : B[X]) ζ = 0 := by
  simp [irregularExponent_def]

/-- The exponent is additive in the polynomial. -/
@[simp]
theorem irregularExponent_add (r : ℕ) (p q : B[X]) (ζ : ℂ) :
    irregularExponent r (p + q) ζ = irregularExponent r p ζ + irregularExponent r q ζ := by
  simp only [irregularExponent_def, coeff_add, smul_add, Finset.sum_add_distrib]
  abel

/-- The exponent of `-p` is the negative of the exponent of `p`. -/
@[simp]
theorem irregularExponent_neg (r : ℕ) (p : B[X]) (ζ : ℂ) :
    irregularExponent r (-p) ζ = -irregularExponent r p ζ := by
  simp only [irregularExponent_def, coeff_neg, smul_neg, Finset.sum_neg_distrib]
  abel

/-- The exponent of `p - q` is the difference of the exponents; for `p = Λᵢ` and `q = Λⱼ` it is the
exponent of the quotient `Eᵢᵢ / Eⱼⱼ` of two diagonal entries of `z^L exp Q`. -/
@[simp]
theorem irregularExponent_sub (r : ℕ) (p q : B[X]) (ζ : ℂ) :
    irregularExponent r (p - q) ζ = irregularExponent r p ζ - irregularExponent r q ζ := by
  simp only [sub_eq_add_neg, irregularExponent_add, irregularExponent_neg]

/-- An algebra homomorphism `φ` carries the exponent of `p` to the exponent of its image `φ p`. For
a character of `B` this is the scalar part of the exponent. -/
@[simp]
theorem irregularExponent_map {B' : Type*} [Ring B'] [Algebra ℂ B'] (φ : B →ₐ[ℂ] B') (r : ℕ)
    (p : B[X]) (ζ : ℂ) :
    irregularExponent r (p.map (φ : B →+* B')) ζ = φ (irregularExponent r p ζ) := by
  simp [irregularExponent_def]

/-- Turning `n` times around the origin, `ζ ↦ ζ + 2πi n`, adds `2πi n p_r` to the exponent: the
term `q` is single-valued and only `p_r log z` changes. -/
theorem irregularExponent_add_int_mul_two_pi_mul_I (r : ℕ) (p : B[X]) (ζ : ℂ) (n : ℤ) :
    irregularExponent r p (ζ + n * (2 * π * I)) =
      irregularExponent r p ζ + (n * (2 * π * I)) • p.coeff r := by
  have h (k : ℕ) : cexp (-(k * (ζ + n * (2 * π * I)))) = cexp (-(k * ζ)) := by
    rw [show -(k * (ζ + n * (2 * π * I))) = -(k * ζ) + ((-(k * n) : ℤ) * (2 * π * I)) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [irregularExponent_def, h, add_smul]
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
    hterm r le_rfl, Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range.1 hk).le]
  simp [add_comm]

end Exponent

section Derivative

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- **The derivative of the exponent.** For `deg p ≤ r`,
`d/dζ irregularExponent r p ζ = exp(−r ζ) p(exp ζ)`: the logarithmic derivative of
`z^(p_r) exp q(z)` with respect to `log z` is `z^(−r) p(z)`. -/
theorem hasDerivAt_irregularExponent {r : ℕ} {p : B[X]} (hp : p.natDegree ≤ r) (ζ : ℂ) :
    HasDerivAt (irregularExponent r p) (cexp (-(r * ζ)) • p.eval (algebraMap ℂ B (cexp ζ))) ζ := by
  have hsum : ∀ k ∈ Finset.range r,
      HasDerivAt (fun ξ ↦ (cexp (-((r - k : ℕ) * ξ)) / (r - k : ℕ)) • p.coeff k)
        (-(cexp (-((r - k : ℕ) * ζ)) • p.coeff k)) ζ := by
    intro k hk
    have hkr : ((r - k : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt (Finset.mem_range.1 hk)).ne'
    convert ((((hasDerivAt_id' ζ).const_mul ((r - k : ℕ) : ℂ)).fun_neg.cexp).div_const
      ((r - k : ℕ) : ℂ)).smul_const (p.coeff k) using 1
    simp [neg_div, hkr]
  rw [show irregularExponent r p = _ from funext (irregularExponent_def r p),
    ← coeff_add_sum_cexp_eq r hp]
  convert ((hasDerivAt_id' ζ).smul_const (p.coeff r)).fun_sub (HasDerivAt.fun_sum hsum) using 1
  rw [one_smul, Finset.sum_neg_distrib, sub_neg_eq_add]

end Derivative

section Matrix

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {ι : Type*} [DecidableEq ι]

/-- The factor `z^L exp Q` of the formal fundamental solution `T z^L exp Q` of a system with
diagonal normal form `diag(Λ₁, …, Λₙ)` of Poincaré rank `r`, in the logarithmic coordinate
`z = exp ζ`: the diagonal matrix with entries `exp (irregularExponent r (Λ j) ζ)`, that is
`exp(ζ (Λⱼ)_r − ∑_{k<r} (Λⱼ)_k exp(−(r − k) ζ) / (r − k))`. -/
def formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) : Matrix ι ι B :=
  diagonal fun j ↦ exp (irregularExponent r (Λ j) ζ)

/-- The defining formula of `TauCeti.formalExponential`. -/
theorem formalExponential_def (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r Λ ζ = diagonal fun j ↦ exp (irregularExponent r (Λ j) ζ) :=
  (rfl)

/-- The diagonal entries of `z^L exp Q`. -/
@[simp]
theorem formalExponential_apply_self (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) (j : ι) :
    formalExponential r Λ ζ j j = exp (irregularExponent r (Λ j) ζ) := by
  simp [formalExponential_def]

/-- The off-diagonal entries of `z^L exp Q` vanish. -/
@[simp]
theorem formalExponential_apply_of_ne (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) {i j : ι} (h : i ≠ j) :
    formalExponential r Λ ζ i j = 0 := by
  simp [formalExponential_def, h]

variable [CompleteSpace B] [Fintype ι]

/-- The factor attached to `−Λ` is a left inverse of `z^L exp Q`. -/
@[simp]
theorem formalExponential_neg_mul_formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r (-Λ) ζ * formalExponential r Λ ζ = 1 := by
  -- `NormedSpace.invertibleExp` is stated for `ℚ`-algebras; restrict the scalars from `ℂ`
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let _ (j : ι) := invertibleExp (irregularExponent r (Λ j) ζ)
  simp [formalExponential_def, ← invOf_exp]

/-- The factor attached to `−Λ` is a right inverse of `z^L exp Q`. -/
@[simp]
theorem formalExponential_mul_formalExponential_neg (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r Λ ζ * formalExponential r (-Λ) ζ = 1 := by
  simpa using formalExponential_neg_mul_formalExponential r (-Λ) ζ

/-- The factor `z^L exp Q` is invertible at every point. -/
theorem isUnit_formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    IsUnit (formalExponential r Λ ζ) :=
  ⟨⟨_, _, formalExponential_mul_formalExponential_neg r Λ ζ,
    formalExponential_neg_mul_formalExponential r Λ ζ⟩, rfl⟩

end Matrix

section Parameter

variable {B P : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormedAddCommGroup P]
  [NormedSpace ℂ P] {s : Set P} {r : ℕ}

/-- The exponent `irregularExponent r (p u) ζ` is holomorphic in the parameter `u` when the
coefficients of `p u` up to degree `r` are. -/
theorem differentiableOn_irregularExponent {p : P → B[X]}
    (hp : ∀ k ≤ r, DifferentiableOn ℂ (fun u ↦ (p u).coeff k) s) (ζ : ℂ) :
    DifferentiableOn ℂ (fun u ↦ irregularExponent r (p u) ζ) s := by
  simp only [irregularExponent_def]
  exact ((hp r le_rfl).fun_const_smul ζ).fun_sub (DifferentiableOn.fun_sum fun k hk ↦
    (hp k (Finset.mem_range.1 hk).le).fun_const_smul _)

/-- The entries of `z^L exp Q` are holomorphic in the parameter `u` when the coefficients of the
diagonal polynomials up to degree `r` are. -/
theorem differentiableOn_formalExponential_apply [CompleteSpace B] {ι : Type*} [DecidableEq ι]
    {Λ : P → ι → B[X]} (hΛ : ∀ j, ∀ k ≤ r, DifferentiableOn ℂ (fun u ↦ (Λ u j).coeff k) s)
    (ζ : ℂ) (i j : ι) : DifferentiableOn ℂ (fun u ↦ formalExponential r (Λ u) ζ i j) s := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [formalExponential_apply_self]
    exact fun u hu ↦ (exp_analytic (𝕂 := ℂ) _).differentiableAt.comp_differentiableWithinAt u
      (differentiableOn_irregularExponent (hΛ i) ζ u hu)
  · simp only [formalExponential_apply_of_ne _ _ _ hij]
    exact differentiableOn_const _

end Parameter

section CommMatrix

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse matrix of `z^L exp Q` is the factor attached to `−Λ`. -/
@[simp]
theorem inv_formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    (formalExponential r Λ ζ)⁻¹ = formalExponential r (-Λ) ζ :=
  Matrix.inv_eq_left_inv (formalExponential_neg_mul_formalExponential r Λ ζ)

/-- The entry `exp (irregularExponent r p ζ)` of `z^L exp Q` solves the scalar normal-form equation
`dy/dζ = exp(−r ζ) p(exp ζ) y`. -/
private lemma hasDerivAt_exp_irregularExponent {r : ℕ} {p : B[X]} (hp : p.natDegree ≤ r) (ζ : ℂ) :
    HasDerivAt (fun ξ ↦ exp (irregularExponent r p ξ))
      (cexp (-(r * ζ)) • (p.eval (algebraMap ℂ B (cexp ζ)) * exp (irregularExponent r p ζ))) ζ := by
  convert HasFDerivAt.comp_hasDerivAt ζ (hasFDerivAt_exp (𝕂 := ℂ))
    (hasDerivAt_irregularExponent hp ζ) using 1
  · rfl
  · simp [mul_comm]

/-- **Formal monodromy.** Turning `n` times around the origin multiplies `z^L exp Q` on the
right by `exp(2πi n L)`, with `L = diag((Λⱼ)_r)`. -/
theorem formalExponential_add_int_mul_two_pi_mul_I (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) (n : ℤ) :
    formalExponential r Λ (ζ + n * (2 * π * I)) =
      formalExponential r Λ ζ * diagonal fun j ↦ exp ((n * (2 * π * I)) • (Λ j).coeff r) := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  simp only [formalExponential_def, diagonal_mul_diagonal,
    irregularExponent_add_int_mul_two_pi_mul_I, NormedSpace.exp_add]

/-- **The exponential part solves the normal-form system.** If every `Λⱼ` has degree at most `r`,
then `E = z^L exp Q` satisfies `dE/dζ = exp(−r ζ) Λ(exp ζ) E`, entrywise. -/
theorem hasDerivAt_formalExponential {r : ℕ} {Λ : ι → B[X]} (hΛ : ∀ j, (Λ j).natDegree ≤ r)
    (ζ : ℂ) (i j : ι) :
    HasDerivAt (fun ξ ↦ formalExponential r Λ ξ i j)
      ((cexp (-(r * ζ)) • ((diagonal fun k ↦ (Λ k).eval (algebraMap ℂ B (cexp ζ))) *
        formalExponential r Λ ζ)) i j) ζ := by
  rcases eq_or_ne i j with rfl | h
  · simpa [formalExponential_def] using hasDerivAt_exp_irregularExponent (hΛ i) ζ
  · simpa [formalExponential_apply_of_ne _ _ _ h, formalExponential_def, h] using
      hasDerivAt_const ζ (0 : B)

/-- **Gauge equation versus system.** Let every `Λⱼ` have degree at most `r` and let
`E = z^L exp Q`. A matrix function `F` solves the gauge equation
`dF/dζ = exp(−r ζ) (M F − F Λ(exp ζ))` at the single point `ζ` exactly when `F E` solves the
system `dW/dζ = exp(−r ζ) M W` at `ζ`, entrywise. The statement is pointwise: if it holds at
every `ζ` of a region with `M = A(exp ζ)`, then `F z^L exp Q` solves `z^(r+1) Y′ = A(z) Y` there
exactly when `F` solves the gauge equation there. -/
theorem hasDerivAt_mul_formalExponential_iff {r : ℕ} {Λ : ι → B[X]}
    (hΛ : ∀ j, (Λ j).natDegree ≤ r) {F : ℂ → Matrix ι ι B} {M : Matrix ι ι B} {ζ : ℂ} :
    (∀ i j, HasDerivAt (fun ξ ↦ (F ξ * formalExponential r Λ ξ) i j)
      ((cexp (-(r * ζ)) • (M * (F ζ * formalExponential r Λ ζ))) i j) ζ) ↔
    ∀ i j, HasDerivAt (fun ξ ↦ F ξ i j)
      ((cexp (-(r * ζ)) • (M * F ζ - F ζ * diagonal fun k ↦ (Λ k).eval (algebraMap ℂ B (cexp ζ))))
        i j) ζ := by
  have hW (i j : ι) (ξ : ℂ) :
      (F ξ * formalExponential r Λ ξ) i j = F ξ i j * exp (irregularExponent r (Λ j) ξ) := by
    simp [formalExponential_def]
  have hMW (i j : ι) : (cexp (-(r * ζ)) • (M * (F ζ * formalExponential r Λ ζ))) i j =
      cexp (-(r * ζ)) • ((M * F ζ) i j * exp (irregularExponent r (Λ j) ζ)) := by
    simp [formalExponential_def, ← Matrix.mul_assoc]
  have hgauge (i j : ι) : (cexp (-(r * ζ)) • (M * F ζ -
      F ζ * diagonal fun k ↦ (Λ k).eval (algebraMap ℂ B (cexp ζ)))) i j =
      cexp (-(r * ζ)) • ((M * F ζ) i j - F ζ i j * (Λ j).eval (algebraMap ℂ B (cexp ζ))) := by
    simp
  simp only [hW, hMW, hgauge]
  refine forall₂_congr fun i j ↦ ⟨fun hFE ↦ ?_, fun hF ↦ ?_⟩
  · -- `F_ij = (F E)_ij · exp(−φⱼ)`
    have hinv := hasDerivAt_exp_irregularExponent (p := -Λ j) (by simpa using hΛ j) ζ
    simp only [irregularExponent_neg, eval_neg] at hinv
    have hcancel (ξ : ℂ) :
        exp (irregularExponent r (Λ j) ξ) * exp (-irregularExponent r (Λ j) ξ) = 1 := by
      have h := congr_fun₂ (formalExponential_mul_formalExponential_neg r Λ ξ) j j
      simpa only [formalExponential_def, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq,
        Pi.neg_apply, irregularExponent_neg] using h
    have hfun : (fun ξ ↦ F ξ i j) = fun ξ ↦
        F ξ i j * exp (irregularExponent r (Λ j) ξ) * exp (-irregularExponent r (Λ j) ξ) := by
      ext ξ
      rw [mul_assoc, hcancel, mul_one]
    rw [hfun]
    convert hFE.mul hinv using 1
    -- product rule, then cancel `exp φⱼ * exp (-φⱼ) = 1`
    conv_lhs => rw [← mul_one (_ • _ : B), ← hcancel ζ]
    simp only [Algebra.smul_def]
    ring
  · convert hF.mul (hasDerivAt_exp_irregularExponent (hΛ j) ζ) using 1
    simp only [Algebra.smul_def]
    ring

end CommMatrix

end TauCeti
