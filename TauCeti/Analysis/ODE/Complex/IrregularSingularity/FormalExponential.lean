/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The exponential part of the formal fundamental solution

Let `X^(r+1) Y′ = A Y` be a linear system of Poincaré rank `r` with formal normal form
`diag(Λ₁, …, Λₙ)`, where the `Λⱼ` are polynomials of degree at most `r` with coefficients in a
commutative Banach algebra `B` over `ℂ`. The formal fundamental solution is `T z^L exp Q`
(M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Theorem 3.3.1, p. 72), where
`T` is the normal-form gauge, `L = diag((Λⱼ)ᵣ)` and `Q = diag(qⱼ)` with
`qⱼ = −∑_{k<r} (Λⱼ)ₖ z^(k−r) / (r − k)`.

In the logarithmic coordinate `z = exp ζ` the factor `z^L exp Q` is the diagonal matrix
`formalExponential r Λ ζ` with entries `exp(ζ (Λⱼ)ᵣ − ∑_{k<r} (Λⱼ)ₖ exp(−(r − k) ζ) / (r − k))`,
an entire function of `ζ` that needs no choice of branch. The `ζ`-derivative of its exponent is
`exp(−rζ) Λⱼ(exp ζ)`, so that it solves the normal-form system
`dE/dζ = exp(−rζ) diag(Λ(exp ζ)) E`. Consequently, if `F` solves the gauge equation
`dF/dζ = exp(−rζ) (A F − F diag(Λ(exp ζ)))`, then `W = F E` solves `dW/dζ = exp(−rζ) A W`.

## Main definitions

* `TauCeti.evalAt Λ z`: the value `Λ(z)` of a polynomial `Λ` with coefficients in an `R`-algebra
  `B` at `z : R`.
* `TauCeti.normalFormExponent r P ζ`: the exponent `ζ Pᵣ − ∑_{k<r} Pₖ exp(−(r − k) ζ) / (r − k)`.
* `TauCeti.formalExponential r Λ ζ`: the diagonal matrix with entries
  `exp (normalFormExponent r (Λ j) ζ)`.

## Main results

* `TauCeti.evalAt_eq_sum_range'`: `Λ(z) = ∑_{i<n} zⁱ Λᵢ` for `deg Λ < n`.
* `TauCeti.cexp_neg_mul_smul_evalAt`: for `deg P ≤ r`,
  `exp(−rζ) P(exp ζ) = Pᵣ + ∑_{k<r} exp(−(r − k) ζ) Pₖ`.
* `TauCeti.hasDerivAt_normalFormExponent`: for `deg P ≤ r`, the derivative of
  `normalFormExponent r P` is `exp(−rζ) P(exp ζ)`; `TauCeti.hasDerivAt_exp_normalFormExponent` is
  the resulting derivative of its exponential, in a commutative Banach algebra.
* `TauCeti.hasDerivAt_formalExponential_apply`: the entries of `formalExponential r Λ` solve
  `dE/dζ = exp(−rζ) diag(Λ(exp ζ)) E` when every `Λⱼ` has degree at most `r`.
* `TauCeti.hasDerivAt_mul_formalExponential_apply`: if `F` solves the gauge equation at `ζ`, then
  `F · formalExponential r Λ` solves `dW/dζ = exp(−rζ) A W` there.
* `TauCeti.formalExponential_mul_formalExponential_neg`, `TauCeti.isUnit_formalExponential`:
  in a Banach algebra, `formalExponential r Λ ζ` is invertible, with inverse
  `formalExponential r (-Λ) ζ`.
-/

public section

namespace TauCeti

open Complex Finset Matrix Polynomial
open scoped Polynomial

section Eval

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]

/-- The value `Λ(z)` of a polynomial `Λ` with coefficients in an `R`-algebra `B` at `z : R`,
that is, `Λ` evaluated at `algebraMap R B z`. -/
noncomputable def evalAt (Λ : B[X]) (z : R) : B :=
  Λ.eval (algebraMap R B z)

theorem evalAt_def (Λ : B[X]) (z : R) : evalAt Λ z = Λ.eval (algebraMap R B z) := (rfl)

@[simp]
theorem evalAt_C (b : B) (z : R) : evalAt (C b) z = b := by
  rw [evalAt_def, eval_C]

@[simp]
theorem evalAt_X (z : R) : evalAt (X : B[X]) z = z • 1 := by
  rw [evalAt_def, eval_X, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem evalAt_add (Λ Λ' : B[X]) (z : R) : evalAt (Λ + Λ') z = evalAt Λ z + evalAt Λ' z := by
  simp only [evalAt_def, eval_add]

/-- Over `B = R`, `evalAt` is the usual evaluation of polynomials. -/
@[simp]
theorem evalAt_self (Λ : R[X]) (z : R) : evalAt Λ z = Λ.eval z := by
  rw [evalAt_def, Algebra.algebraMap_self, RingHom.id_apply]

/-- `evalAt Λ z = ∑_{i < n} zⁱ Λᵢ` for every `n` larger than the degree of `Λ`. -/
theorem evalAt_eq_sum_range' {Λ : B[X]} {n : ℕ} (hn : Λ.natDegree < n) (z : R) :
    evalAt Λ z = ∑ i ∈ range n, z ^ i • Λ.coeff i := by
  rw [evalAt_def, eval_eq_sum_range' hn]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow, ← Algebra.commutes, Algebra.smul_def]

end Eval

section Exponential

variable {ι B : Type*}

section Definitions

variable [Ring B] [Module ℂ B]

/-- The exponent `ζ Pᵣ − ∑_{k<r} Pₖ exp(−(r − k) ζ) / (r − k)` of the exponential part of the
formal fundamental solution, for a polynomial `P` with coefficients in `B`, in the logarithmic
coordinate `z = exp ζ`. Coefficients of `P` of order above `r` do not enter. -/
noncomputable def normalFormExponent (r : ℕ) (P : B[X]) (ζ : ℂ) : B :=
  ζ • P.coeff r - ∑ k ∈ range r, (cexp (-(((r - k : ℕ) : ℂ) * ζ)) / ((r - k : ℕ) : ℂ)) • P.coeff k

theorem normalFormExponent_def (r : ℕ) (P : B[X]) (ζ : ℂ) :
    normalFormExponent r P ζ = ζ • P.coeff r -
      ∑ k ∈ range r, (cexp (-(((r - k : ℕ) : ℂ) * ζ)) / ((r - k : ℕ) : ℂ)) • P.coeff k := (rfl)

@[simp]
theorem normalFormExponent_zero (P : B[X]) (ζ : ℂ) : normalFormExponent 0 P ζ = ζ • P.coeff 0 := by
  rw [normalFormExponent_def, range_zero, sum_empty, sub_zero]

@[simp]
theorem normalFormExponent_neg (r : ℕ) (P : B[X]) (ζ : ℂ) :
    normalFormExponent r (-P) ζ = -normalFormExponent r P ζ := by
  simp only [normalFormExponent_def, coeff_neg, smul_neg, sum_neg_distrib, neg_sub_neg, neg_sub]

variable [TopologicalSpace B] [IsTopologicalRing B] [DecidableEq ι]

/-- The exponential part `exp(L ζ + Q(exp ζ))` of the formal fundamental solution of a system
with normal form `diag(Λ₁, …, Λₙ)` of Poincaré rank `r`, in the logarithmic coordinate
`z = exp ζ`: the diagonal matrix with entries `exp (normalFormExponent r (Λ j) ζ)`, where
`L = diag((Λⱼ)ᵣ)` and `Q = −∑_{k<r} diag((Λⱼ)ₖ) z^(k−r) / (r − k)`. -/
noncomputable def formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) : Matrix ι ι B :=
  diagonal fun j => NormedSpace.exp (normalFormExponent r (Λ j) ζ)

theorem formalExponential_def (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r Λ ζ = diagonal fun j => NormedSpace.exp (normalFormExponent r (Λ j) ζ) :=
  (rfl)

/-- At Poincaré rank `0`, `formalExponential 0 Λ ζ = diag(exp(ζ Λⱼ(0)))`, that is, `z^L`. -/
@[simp]
theorem formalExponential_zero (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential 0 Λ ζ = diagonal fun j => NormedSpace.exp (ζ • (Λ j).coeff 0) := by
  simp only [formalExponential_def, normalFormExponent_zero]

end Definitions

section Derivative

section Algebra

variable [Semiring B] [Algebra ℂ B]

/-- For `deg P ≤ r`, `exp(−rζ) P(exp ζ) = Pᵣ + ∑_{k<r} exp(−(r − k) ζ) Pₖ`. -/
theorem cexp_neg_mul_smul_evalAt {r : ℕ} {P : B[X]} (hP : P.natDegree ≤ r) (ζ : ℂ) :
    cexp (-(r * ζ)) • evalAt P (cexp ζ) =
      P.coeff r + ∑ k ∈ range r, cexp (-(((r - k : ℕ) : ℂ) * ζ)) • P.coeff k := by
  rw [evalAt_eq_sum_range' (Nat.lt_succ_of_le hP), sum_range_succ, smul_add, smul_sum, add_comm]
  congr 1
  · rw [smul_smul, ← Complex.exp_natCast_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_smul]
  · refine sum_congr rfl fun k hk => ?_
    rw [smul_smul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      Nat.cast_sub (mem_range.1 hk).le]
    congr 2
    ring

end Algebra

section NormedRing

variable [NormedRing B] [NormedAlgebra ℂ B]

/-- For `deg P ≤ r`, the derivative of `normalFormExponent r P` at `ζ` is `exp(−rζ) P(exp ζ)`. -/
theorem hasDerivAt_normalFormExponent {r : ℕ} {P : B[X]} (hP : P.natDegree ≤ r) (ζ : ℂ) :
    HasDerivAt (normalFormExponent r P) (cexp (-(r * ζ)) • evalAt P (cexp ζ)) ζ := by
  have hsum : HasDerivAt (fun y => ∑ k ∈ range r,
      (cexp (-(((r - k : ℕ) : ℂ) * y)) / ((r - k : ℕ) : ℂ)) • P.coeff k)
      (∑ k ∈ range r, -(cexp (-(((r - k : ℕ) : ℂ) * ζ)) • P.coeff k)) ζ := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hm : ((r - k : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt (mem_range.1 hk))
    have h := (((hasDerivAt_id' ζ).const_mul (-((r - k : ℕ) : ℂ))).cexp.div_const
      ((r - k : ℕ) : ℂ)).smul_const (P.coeff k)
    simp only [neg_mul, mul_one] at h
    convert h using 1
    rw [← neg_smul]
    congr 1
    field_simp
  have h := ((hasDerivAt_id' ζ).smul_const (P.coeff r)).fun_sub hsum
  rw [one_smul, sum_neg_distrib, sub_neg_eq_add, ← cexp_neg_mul_smul_evalAt hP] at h
  rwa [show normalFormExponent r P = _ from funext (normalFormExponent_def r P)]

variable [CompleteSpace B] [Fintype ι] [DecidableEq ι]

/-- `formalExponential r (-Λ) ζ` is the inverse of `formalExponential r Λ ζ`. -/
theorem formalExponential_mul_formalExponential_neg (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    formalExponential r Λ ζ * formalExponential r (-Λ) ζ = 1 := by
  simp only [formalExponential_def, diagonal_mul_diagonal, Pi.neg_apply, normalFormExponent_neg]
  rw [← diagonal_one]
  congr 1
  funext j
  have hB : ∀ x : B, x ∈ Metric.eball (0 : B) (NormedSpace.expSeries ℂ B).radius := fun x =>
    (NormedSpace.expSeries_radius_eq_top ℂ B).symm ▸ edist_lt_top _ _
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (Commute.neg_right (Commute.refl _)) (hB _)
    (hB _), add_neg_cancel, NormedSpace.exp_zero]

theorem isUnit_formalExponential (r : ℕ) (Λ : ι → B[X]) (ζ : ℂ) :
    IsUnit (formalExponential r Λ ζ) :=
  ⟨⟨_, _, formalExponential_mul_formalExponential_neg r Λ ζ, by
    simpa only [neg_neg] using formalExponential_mul_formalExponential_neg r (-Λ) ζ⟩, rfl⟩

end NormedRing

section NormedCommRing

variable [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- For `deg P ≤ r`, `exp (normalFormExponent r P ζ)` solves `dE/dζ = exp(−rζ) P(exp ζ) E`. -/
theorem hasDerivAt_exp_normalFormExponent {r : ℕ} {P : B[X]} (hP : P.natDegree ≤ r) (ζ : ℂ) :
    HasDerivAt (fun ξ => NormedSpace.exp (normalFormExponent r P ξ))
      (cexp (-(r * ζ)) • evalAt P (cexp ζ) * NormedSpace.exp (normalFormExponent r P ζ)) ζ := by
  have h := (hasFDerivAt_exp (𝕂 := ℂ)).comp_hasDerivAt ζ (hasDerivAt_normalFormExponent hP ζ)
  rwa [_root_.smul_apply, one_apply_eq_self, smul_eq_mul, mul_comm] at h

variable [Fintype ι] [DecidableEq ι]

/-- If `Λⱼ` has degree at most `r`, the `j`-th column of `formalExponential r Λ` solves the
normal-form system `dE/dζ = exp(−rζ) diag(Λ(exp ζ)) E`. -/
theorem hasDerivAt_formalExponential_apply {r : ℕ} {Λ : ι → B[X]} {j : ι}
    (hΛ : (Λ j).natDegree ≤ r) (i : ι) (ζ : ℂ) :
    HasDerivAt (fun ξ => formalExponential r Λ ξ i j)
      ((cexp (-(r * ζ)) • (diagonal (fun k => evalAt (Λ k) (cexp ζ)) *
        formalExponential r Λ ζ)) i j) ζ := by
  simp only [formalExponential_def, diagonal_mul_diagonal, Matrix.smul_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [diagonal_apply_eq]
    rw [← smul_mul_assoc]
    exact hasDerivAt_exp_normalFormExponent hΛ ζ
  · simp only [diagonal_apply_ne _ hij, smul_zero]
    exact hasDerivAt_const ζ 0

/-- **The actual fundamental solution.** Let `Λⱼ` have degree at most `r`. If the `(i, j)` entry
of `F` satisfies the gauge equation `dF/dζ = exp(−rζ) (A F − F diag(Λ(exp ζ)))` at `ζ`, for a
matrix `A` (in applications the value `A(exp ζ)` of the coefficient matrix of the system), then
the `(i, j)` entry of `W = F · formalExponential r Λ` satisfies `dW/dζ = exp(−rζ) A W` at `ζ`. -/
theorem hasDerivAt_mul_formalExponential_apply {r : ℕ} {Λ : ι → B[X]} {F : ℂ → Matrix ι ι B}
    {A : Matrix ι ι B} {ζ : ℂ} {i j : ι} (hΛ : (Λ j).natDegree ≤ r)
    (hF : HasDerivAt (fun ξ => F ξ i j)
      ((cexp (-(r * ζ)) • (A * F ζ - F ζ * diagonal fun k => evalAt (Λ k) (cexp ζ))) i j) ζ) :
    HasDerivAt (fun ξ => (F ξ * formalExponential r Λ ξ) i j)
      ((cexp (-(r * ζ)) • (A * (F ζ * formalExponential r Λ ζ))) i j) ζ := by
  simp only [formalExponential_def, mul_diagonal, ← Matrix.mul_assoc, Matrix.smul_apply,
    Matrix.sub_apply] at hF ⊢
  convert hF.mul (hasDerivAt_exp_normalFormExponent hΛ ζ) using 1
  simp only [Algebra.smul_def]
  ring

end NormedCommRing

end Derivative

end Exponential

end TauCeti
