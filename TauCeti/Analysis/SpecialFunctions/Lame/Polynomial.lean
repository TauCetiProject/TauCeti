/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.SpecialFunctions.Lame.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Polynomial.CompOneSubX
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi

/-!
# Lamé polynomials and their polynomial eigenproblem

For `n ∈ ℕ`, a **Lamé polynomial** of order `n` is a solution of Lamé's equation
`w'' + (h − n(n + 1) k² sn² z) w = 0` of the form

`w(z) = sn^s(z) cn^c(z) dn^d(z) P(sn² z)`,

with `s, c, d ∈ {0, 1}`, a nonzero real polynomial `P` and `2 deg P + s + c + d = n`
(Whittaker–Watson §23.2; DLMF §29.12(i)). The triple `(s, c, d)` is its *type*; DLMF's eight
names `u, s, c, d, sc, sd, cd, scd` list the factors present.

Inserting `w = sn^s cn^c dn^d P(sn²)` in Lamé's equation and writing `ξ = sn² z` turns the
equation into a second-order equation for `P` with polynomial coefficients in `ξ`, the algebraic
form of the equation after the type factor is split off (Whittaker–Watson §23.41). This file
packages that equation as a linear operator on `ℝ[X]`, so that Lamé polynomials of a given type are
exactly the eigenvectors of fixed degree, with eigenvalue `h`.

## Main definitions

* `TauCeti.lameTypeFactor k s c d z`: the type factor `sn^s cn^c dn^d` at `z`.
* `TauCeti.lameTypeDegree s c d`: its number of factors `s + c + d`.
* `TauCeti.lamePolynomialOperator ν k s c d`: the linear operator `L` on `ℝ[X]` with
  `L P = −4ξ(1 − ξ)(1 − k²ξ) P'' − 2A(ξ) P' + (h₀ + (ν(ν + 1) − t(t + 1)) k² ξ) P`, where
  `A(ξ) = (1 + 2s)(1 − ξ)(1 − k²ξ) − (1 + 2c) ξ(1 − k²ξ) − (1 + 2d) k² ξ(1 − ξ)`,
  `h₀ = s(1 + k²) + c + d k² + 2sc + 2sd k²` and `t = s + c + d`.
* `TauCeti.IsLamePolynomial n k h s c d P`: `sn^s cn^c dn^d P(sn²)` is a Lamé polynomial of order
  `n` with eigenvalue `h`; `TauCeti.isLamePolynomial_def` unfolds it without assuming `k² < 1`.

## Main results

* `TauCeti.lame_jacobi_form_eq_lameTypeFactor_mul_eval`: for `k² < 1`, the left side of Lamé's
  equation at `z` for `w = sn^s cn^c dn^d P(sn²)` is `sn^s cn^c dn^d (h P − L P)(sn² z)`.
* `TauCeti.isHillSolution_lameTypeFactor_mul_eval_iff`: for `k² < 1`, real `ν` and `h`,
  `sn^s cn^c dn^d P(sn²)` solves Lamé's equation on `ℝ` exactly when `L P = h P`.
* `TauCeti.isLamePolynomial_iff`: a Lamé polynomial of type `(s, c, d)` is an eigenvector of
  `L` with eigenvalue `h` and degree `(n − s − c − d)/2`, and conversely.
* `TauCeti.finite_setOf_isLamePolynomial`, `TauCeti.ncard_setOf_isLamePolynomial_le`: for `k² < 1`
  and each type there are at most `(n − s − c − d)/2 + 1` eigenvalues `h` with a Lamé polynomial
  of that type.
* `TauCeti.isLamePolynomial_iff_hasEigenvector`: for `k ≠ 0` and `k² < 1`, the degree condition
  is automatic, so the Lamé polynomials of type `(s, c, d)` are exactly the polynomial eigenvectors
  of `L`.
* `TauCeti.exists_strictMono_range_eq_setOf_isLamePolynomial`,
  `TauCeti.ncard_setOf_isLamePolynomial`: for `k ≠ 0`, `k² < 1` and `n = 2m + s + c + d` there are
  exactly `m + 1` such eigenvalues `h`, and they are real and distinct.
* `TauCeti.IsLamePolynomial.exists_eq_smul`: for `k ≠ 0` and `k² < 1`, the Lamé polynomial of a
  given order, type and eigenvalue is unique up to a factor.
* `TauCeti.isLamePolynomial_one`: for each type, `sn^s cn^c dn^d` itself is a Lamé polynomial of
  order `s + c + d`, with eigenvalue `h₀`. For `n = 1` these are `sn`, `cn`, `dn` with
  `h = 1 + k², 1, k²` (`isLamePolynomial_jacobiSn`, `isLamePolynomial_jacobiCn`,
  `isLamePolynomial_jacobiDn`).

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §§23.2, 23.21–23.24 and 23.41.
* NIST *Digital Library of Mathematical Functions*, §29.12(i), <https://dlmf.nist.gov/29.12>.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, §1.5.
-/

public section

noncomputable section

open Polynomial Set
open scoped Real

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn jacobiAm legendreK)

/-- The type factor `sn^s cn^c dn^d` of a Lamé polynomial at `z`, for `s c d : Bool`. -/
def lameTypeFactor (k : ℝ) (s c d : Bool) (z : ℝ) : ℝ :=
  (if s then jacobiSn k z else 1) * (if c then jacobiCn k z else 1) *
    (if d then jacobiDn k z else 1)

/-- The defining formula of `lameTypeFactor`. -/
theorem lameTypeFactor_def (k : ℝ) (s c d : Bool) (z : ℝ) :
    lameTypeFactor k s c d z = (if s then jacobiSn k z else 1) *
      (if c then jacobiCn k z else 1) * (if d then jacobiDn k z else 1) := (rfl)

/-- The number of factors `s + c + d` in the type factor `sn^s cn^c dn^d`. -/
def lameTypeDegree (s c d : Bool) : ℕ :=
  s.toNat + c.toNat + d.toNat

/-- The defining formula of `lameTypeDegree`. -/
theorem lameTypeDegree_def (s c d : Bool) :
    lameTypeDegree s c d = s.toNat + c.toNat + d.toNat := (rfl)

/-- The type `scd` has three factors. -/
@[simp]
theorem lameTypeDegree_scd : lameTypeDegree true true true = 3 := (rfl)

/-- The operator on `ℝ[X]` whose eigenvectors are the polynomial parts `P` of the solutions
`sn^s cn^c dn^d P(sn²)` of Lamé's equation `w'' + (h − ν(ν + 1) k² sn²) w = 0`, with the
eigenvalue `h`. In the variable `ξ = sn²` it is
`P ↦ −4ξ(1 − ξ)(1 − k²ξ) P'' − 2A(ξ) P' + (h₀ + (ν(ν + 1) − t(t + 1)) k² ξ) P` with
`A(ξ) = (1 + 2s)(1 − ξ)(1 − k²ξ) − (1 + 2c) ξ(1 − k²ξ) − (1 + 2d) k² ξ(1 − ξ)`,
`h₀ = s(1 + k²) + c + d k² + 2sc + 2sd k²` and `t = s + c + d`. -/
def lamePolynomialOperator (ν k : ℝ) (s c d : Bool) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P :=
    -(4 * X * (1 - X) * (1 - C (k ^ 2) * X)) * derivative (derivative P) -
      2 * (C (1 + 2 * (s.toNat : ℝ)) * (1 - X) * (1 - C (k ^ 2) * X) -
          C (1 + 2 * (c.toNat : ℝ)) * X * (1 - C (k ^ 2) * X) -
          C ((1 + 2 * (d.toNat : ℝ)) * k ^ 2) * X * (1 - X)) * derivative P +
      (C ((s.toNat : ℝ) * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 +
            2 * s.toNat * c.toNat + 2 * s.toNat * d.toNat * k ^ 2) +
          C ((ν * (ν + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2) * X) * P
  map_add' P Q := by
    simp only [map_add]
    ring
  map_smul' r P := by
    simp only [smul_eq_C_mul, derivative_C_mul, RingHom.id_apply]
    ring

/-- The formula of `lamePolynomialOperator`. -/
theorem lamePolynomialOperator_apply (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) :
    lamePolynomialOperator ν k s c d P =
      -(4 * X * (1 - X) * (1 - C (k ^ 2) * X)) * derivative (derivative P) -
        2 * (C (1 + 2 * (s.toNat : ℝ)) * (1 - X) * (1 - C (k ^ 2) * X) -
            C (1 + 2 * (c.toNat : ℝ)) * X * (1 - C (k ^ 2) * X) -
            C ((1 + 2 * (d.toNat : ℝ)) * k ^ 2) * X * (1 - X)) * derivative P +
        (C ((s.toNat : ℝ) * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 +
              2 * s.toNat * c.toNat + 2 * s.toNat * d.toNat * k ^ 2) +
            C ((ν * (ν + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2) * X) *
          P := (rfl)

/-- `sn^s cn^c dn^d P(sn²)` is a **Lamé polynomial** of order `n` with eigenvalue `h`: `P ≠ 0`,
`2 deg P + s + c + d = n`, and it solves Lamé's equation with `ν = n` on `ℝ`
(Whittaker–Watson §23.2; DLMF §29.12(i)). -/
def IsLamePolynomial (n : ℕ) (k h : ℝ) (s c d : Bool) (P : ℝ[X]) : Prop :=
  P ≠ 0 ∧ 2 * P.natDegree + lameTypeDegree s c d = n ∧
    IsHillSolution (lamePotential n k) h
      (fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ))

/-- The defining property of `IsLamePolynomial`. -/
theorem isLamePolynomial_def {n : ℕ} {k h : ℝ} {s c d : Bool} {P : ℝ[X]} :
    IsLamePolynomial n k h s c d P ↔ P ≠ 0 ∧ 2 * P.natDegree + lameTypeDegree s c d = n ∧
      IsHillSolution (lamePotential n k) h
        (fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) :=
  Iff.rfl

namespace IsLamePolynomial

variable {n : ℕ} {k h : ℝ} {s c d : Bool} {P : ℝ[X]}

/-- The polynomial part of a Lamé polynomial is nonzero. -/
theorem ne_zero (hP : IsLamePolynomial n k h s c d P) : P ≠ 0 :=
  hP.1

/-- The order of a Lamé polynomial is `2 deg P + s + c + d`. -/
theorem two_mul_natDegree_add_lameTypeDegree (hP : IsLamePolynomial n k h s c d P) :
    2 * P.natDegree + lameTypeDegree s c d = n :=
  hP.2.1

/-- A Lamé polynomial solves Lamé's equation with `ν = n` and eigenvalue `h` on `ℝ`. -/
theorem isHillSolution (hP : IsLamePolynomial n k h s c d P) :
    IsHillSolution (lamePotential n k) h
      (fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) :=
  hP.2.2

end IsLamePolynomial

/-! ### Derivatives of the type factors -/

section Factors

variable {k : ℝ}

private theorem hasDerivAt_snFactor (hk : k ^ 2 < 1) (s : Bool) (z : ℝ) :
    HasDerivAt (fun z ↦ if s then jacobiSn k z else 1)
      (if s then jacobiCn k z * jacobiDn k z else 0) z := by
  cases s
  · exact hasDerivAt_const z 1
  · exact Real.hasDerivAt_jacobiSn hk z

private theorem hasDerivAt_snFactor_deriv (hk : k ^ 2 < 1) (s : Bool) (z : ℝ) :
    HasDerivAt (fun z ↦ if s then jacobiCn k z * jacobiDn k z else 0)
      ((if s then jacobiSn k z else 1) * ((s.toNat : ℝ) *
        (-(1 + k ^ 2) + 2 * k ^ 2 * jacobiSn k z ^ 2))) z := by
  cases s
  · simpa using hasDerivAt_const z (0 : ℝ)
  · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
    convert Real.hasDerivAt_jacobiCn_mul_jacobiDn hk z using 1
    ring

private theorem hasDerivAt_cnFactor (hk : k ^ 2 < 1) (c : Bool) (z : ℝ) :
    HasDerivAt (fun z ↦ if c then jacobiCn k z else 1)
      (if c then -jacobiSn k z * jacobiDn k z else 0) z := by
  cases c
  · exact hasDerivAt_const z 1
  · exact Real.hasDerivAt_jacobiCn hk z

private theorem hasDerivAt_cnFactor_deriv (hk : k ^ 2 < 1) (c : Bool) (z : ℝ) :
    HasDerivAt (fun z ↦ if c then -jacobiSn k z * jacobiDn k z else 0)
      ((if c then jacobiCn k z else 1) * ((c.toNat : ℝ) *
        (-1 + 2 * k ^ 2 * jacobiSn k z ^ 2))) z := by
  cases c
  · simpa using hasDerivAt_const z (0 : ℝ)
  · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
    convert HasDerivAt.mul (HasDerivAt.neg (Real.hasDerivAt_jacobiSn hk z))
      (Real.hasDerivAt_jacobiDn hk z) using 1
    rw [Pi.neg_apply]
    linear_combination jacobiCn k z * Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le z

private theorem hasDerivAt_dnFactor (hk : k ^ 2 < 1) (d : Bool) (z : ℝ) :
    HasDerivAt (fun z ↦ if d then jacobiDn k z else 1)
      (if d then -k ^ 2 * jacobiSn k z * jacobiCn k z else 0) z := by
  cases d
  · exact hasDerivAt_const z 1
  · exact Real.hasDerivAt_jacobiDn hk z

private theorem hasDerivAt_dnFactor_deriv (hk : k ^ 2 < 1) (d : Bool) (z : ℝ) :
    HasDerivAt (fun z ↦ if d then -k ^ 2 * jacobiSn k z * jacobiCn k z else 0)
      ((if d then jacobiDn k z else 1) * ((d.toNat : ℝ) *
        (-k ^ 2 + 2 * k ^ 2 * jacobiSn k z ^ 2))) z := by
  cases d
  · simpa using hasDerivAt_const z (0 : ℝ)
  · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
    convert HasDerivAt.mul (HasDerivAt.const_mul (-k ^ 2) (Real.hasDerivAt_jacobiSn hk z))
      (Real.hasDerivAt_jacobiCn hk z) using 1
    linear_combination k ^ 2 * jacobiDn k z * Real.jacobiSn_sq_add_jacobiCn_sq k z

/-- Products of the first derivatives of the type factors, and of each first derivative with
`sn cn dn`, as multiples of the type factors by polynomials in `sn²`. -/
private theorem factor_products {k : ℝ} (hk : k ^ 2 ≤ 1) (s c d : Bool) (z : ℝ) :
    (if s then jacobiCn k z * jacobiDn k z else 0) *
          (if c then -jacobiSn k z * jacobiDn k z else 0) =
        (if s then jacobiSn k z else 1) * (if c then jacobiCn k z else 1) *
          ((s.toNat : ℝ) * c.toNat * -(1 - k ^ 2 * jacobiSn k z ^ 2)) ∧
      (if s then jacobiCn k z * jacobiDn k z else 0) *
          (if d then -k ^ 2 * jacobiSn k z * jacobiCn k z else 0) =
        (if s then jacobiSn k z else 1) * (if d then jacobiDn k z else 1) *
          ((s.toNat : ℝ) * d.toNat * -(k ^ 2 * (1 - jacobiSn k z ^ 2))) ∧
      (if c then -jacobiSn k z * jacobiDn k z else 0) *
          (if d then -k ^ 2 * jacobiSn k z * jacobiCn k z else 0) =
        (if c then jacobiCn k z else 1) * (if d then jacobiDn k z else 1) *
          ((c.toNat : ℝ) * d.toNat * (k ^ 2 * jacobiSn k z ^ 2)) ∧
      (if s then jacobiCn k z * jacobiDn k z else 0) *
          (jacobiSn k z * (jacobiCn k z * jacobiDn k z)) =
        (if s then jacobiSn k z else 1) *
          ((s.toNat : ℝ) * ((1 - jacobiSn k z ^ 2) * (1 - k ^ 2 * jacobiSn k z ^ 2))) ∧
      (if c then -jacobiSn k z * jacobiDn k z else 0) *
          (jacobiSn k z * (jacobiCn k z * jacobiDn k z)) =
        (if c then jacobiCn k z else 1) *
          ((c.toNat : ℝ) * -(jacobiSn k z ^ 2 * (1 - k ^ 2 * jacobiSn k z ^ 2))) ∧
      (if d then -k ^ 2 * jacobiSn k z * jacobiCn k z else 0) *
          (jacobiSn k z * (jacobiCn k z * jacobiDn k z)) =
        (if d then jacobiDn k z else 1) *
          ((d.toNat : ℝ) * -(k ^ 2 * jacobiSn k z ^ 2 * (1 - jacobiSn k z ^ 2))) := by
  have hcn := Real.jacobiSn_sq_add_jacobiCn_sq k z
  have hdn := Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases s <;> cases c
    case true.true =>
      simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      linear_combination (-(jacobiSn k z * jacobiCn k z)) * hdn
    all_goals simp
  · cases s <;> cases d
    case true.true =>
      simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      linear_combination (-(k ^ 2 * jacobiSn k z * jacobiDn k z)) * hcn
    all_goals simp
  · cases c <;> cases d
    case true.true =>
      simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      ring
    all_goals simp
  · cases s
    case true =>
      simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      linear_combination (jacobiSn k z * jacobiDn k z ^ 2) * hcn +
        (jacobiSn k z * (1 - jacobiSn k z ^ 2)) * hdn
    case false => simp
  · cases c
    case true =>
      simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      linear_combination (-(jacobiSn k z ^ 2 * jacobiCn k z)) * hdn
    case false => simp
  · cases d
    case true =>
      simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      linear_combination (-(k ^ 2 * jacobiSn k z ^ 2 * jacobiDn k z)) * hcn
    case false => simp

end Factors

/-- The function `sn^s cn^c dn^d P(sn²)` is differentiable for `k² < 1`. -/
private theorem differentiable_lameTypeFactor_mul_eval {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool)
    (P : ℝ[X]) :
    Differentiable ℝ fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) := fun x ↦
  ((((hasDerivAt_snFactor hk s x).mul (hasDerivAt_cnFactor hk c x)).mul
    (hasDerivAt_dnFactor hk d x)).mul
      (HasDerivAt.comp x (P.hasDerivAt _) (Real.hasDerivAt_jacobiSn_sq hk x))).differentiableAt

/-- The derivative of `w = sn^s cn^c dn^d P(sn²)` has derivative
`sn^s cn^c dn^d (h P − L P)(sn²) − (h − ν(ν + 1) k² sn²) w` at `z`, for `k² < 1`. -/
private theorem hasDerivAt_deriv_lameTypeFactor_mul_eval {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ)
    (s c d : Bool) (P : ℝ[X]) (z : ℝ) :
    HasDerivAt (deriv fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2))
      (lameTypeFactor k s c d z *
          (h • P - lamePolynomialOperator ν k s c d P).eval (jacobiSn k z ^ 2) -
        (h + lamePotential ν k z) * (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2))) z := by
  have hF (x : ℝ) := ((hasDerivAt_snFactor hk s x).mul (hasDerivAt_cnFactor hk c x)).mul
    (hasDerivAt_dnFactor hk d x)
  have hF₁ (x : ℝ) := ((((hasDerivAt_snFactor_deriv hk s x).mul (hasDerivAt_cnFactor hk c x)).add
    ((hasDerivAt_snFactor hk s x).mul (hasDerivAt_cnFactor_deriv hk c x))).mul
      (hasDerivAt_dnFactor hk d x)).add
    (((hasDerivAt_snFactor hk s x).mul (hasDerivAt_cnFactor hk c x)).mul
      (hasDerivAt_dnFactor_deriv hk d x))
  have hG (x : ℝ) := HasDerivAt.comp x (P.hasDerivAt _) (Real.hasDerivAt_jacobiSn_sq hk x)
  have hG₁ (x : ℝ) := HasDerivAt.mul
    (HasDerivAt.comp x (P.derivative.hasDerivAt _) (Real.hasDerivAt_jacobiSn_sq hk x))
    (HasDerivAt.mul (HasDerivAt.const_mul 2 (Real.hasDerivAt_jacobiSn hk x))
      (Real.hasDerivAt_jacobiCn_mul_jacobiDn hk x))
  have hw (x : ℝ) : HasDerivAt (fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2))
      _ x :=
    (hF x).mul (hG x)
  have hw₁ : HasDerivAt (deriv fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2))
      _ z :=
    (((hF₁ z).mul (hG z)).add ((hF z).mul (hG₁ z))).congr_of_eventuallyEq
      (.of_forall fun x ↦ (hw x).deriv)
  refine hw₁.congr_deriv ?_
  obtain ⟨hsc, hsd, hcd, hsm, hcm, hdm⟩ := factor_products hk.le s c d z
  have hcndn := Real.jacobiCn_mul_jacobiDn_sq hk.le z
  have toNat_sq (b : Bool) : (b.toNat : ℝ) ^ 2 = b.toNat := by cases b <;> simp
  simp only [lamePolynomialOperator_apply, eval_sub, smul_eq_C_mul, eval_add, eval_mul,
    eval_neg, eval_C, eval_X, eval_one, eval_ofNat, lamePotential_def,
    lameTypeFactor_def, lameTypeDegree_def, Nat.cast_add, Pi.mul_apply, Pi.add_apply,
    Function.comp_apply]
  linear_combination
    (2 * (if d then jacobiDn k z else 1) * P.eval (jacobiSn k z ^ 2)) * hsc +
    (2 * (if c then jacobiCn k z else 1) * P.eval (jacobiSn k z ^ 2)) * hsd +
    (2 * (if s then jacobiSn k z else 1) * P.eval (jacobiSn k z ^ 2)) * hcd +
    (4 * (if c then jacobiCn k z else 1) * (if d then jacobiDn k z else 1) *
      P.derivative.eval (jacobiSn k z ^ 2)) * hsm +
    (4 * (if s then jacobiSn k z else 1) * (if d then jacobiDn k z else 1) *
      P.derivative.eval (jacobiSn k z ^ 2)) * hcm +
    (4 * (if s then jacobiSn k z else 1) * (if c then jacobiCn k z else 1) *
      P.derivative.eval (jacobiSn k z ^ 2)) * hdm +
    ((if s then jacobiSn k z else 1) * (if c then jacobiCn k z else 1) *
      (if d then jacobiDn k z else 1) *
      (4 * jacobiSn k z ^ 2 * P.derivative.derivative.eval (jacobiSn k z ^ 2) +
        2 * P.derivative.eval (jacobiSn k z ^ 2))) * hcndn -
    ((if s then jacobiSn k z else 1) * (if c then jacobiCn k z else 1) *
      (if d then jacobiDn k z else 1) * P.eval (jacobiSn k z ^ 2) * k ^ 2 * jacobiSn k z ^ 2) *
      (toNat_sq s + toNat_sq c + toNat_sq d)

/-- **Lamé's equation for `sn^s cn^c dn^d P(sn²)`.** For `k² < 1`, the left side
`w'' + (h − ν(ν + 1) k² sn²) w` of Lamé's equation at `z` for `w = sn^s cn^c dn^d P(sn²)` is
`sn^s cn^c dn^d (h P − L P)(sn² z)`, where `L = lamePolynomialOperator ν k s c d`. -/
theorem lame_jacobi_form_eq_lameTypeFactor_mul_eval {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ)
    (s c d : Bool) (P : ℝ[X]) (z : ℝ) :
    deriv (deriv fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) z +
        (h + lamePotential ν k z) * (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) =
      lameTypeFactor k s c d z *
        (h • P - lamePolynomialOperator ν k s c d P).eval (jacobiSn k z ^ 2) := by
  rw [(hasDerivAt_deriv_lameTypeFactor_mul_eval hk ν h s c d P z).deriv]
  ring

/-- For `k² < 1`, a polynomial `E` with `sn^s cn^c dn^d E(sn²) = 0` on `ℝ` is zero, because
`sn²` takes infinitely many values on `(0, K)`, where the type factor does not vanish. -/
private theorem eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero {k : ℝ} (hk : k ^ 2 < 1)
    {s c d : Bool} {E : ℝ[X]}
    (hE : ∀ z, lameTypeFactor k s c d z * E.eval (jacobiSn k z ^ 2) = 0) : E = 0 := by
  have ham (z : ℝ) (hz : z ∈ Ioo 0 (legendreK k)) : jacobiAm k z ∈ Ioo 0 (π / 2) := by
    have h := Real.strictMono_jacobiAm k
    exact ⟨Real.jacobiAm_zero k ▸ h hz.1, Real.jacobiAm_legendreK hk ▸ h hz.2⟩
  have hsn (z : ℝ) (hz : z ∈ Ioo 0 (legendreK k)) : 0 < jacobiSn k z :=
    (Real.jacobiSn_def k z).symm ▸
      Real.sin_pos_of_pos_of_lt_pi (ham z hz).1 (by linarith [(ham z hz).2, Real.pi_pos])
  have hcn (z : ℝ) (hz : z ∈ Ioo 0 (legendreK k)) : 0 < jacobiCn k z :=
    (Real.jacobiCn_def k z).symm ▸
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(ham z hz).1, Real.pi_pos], (ham z hz).2⟩
  refine eq_zero_of_infinite_isRoot E (infinite_of_injOn_mapsTo (s := Ioo 0 (legendreK k))
    (f := fun z ↦ jacobiSn k z ^ 2) (fun x hx y hy hxy ↦ ?_) (fun z hz ↦ ?_)
    (Ioo_infinite (Real.legendreK_pos hk)))
  · have hxy' : jacobiSn k x = jacobiSn k y :=
      (pow_left_inj₀ (hsn x hx).le (hsn y hy).le two_ne_zero).1 hxy
    have hmem (u : ℝ) (hu : u ∈ Ioo 0 (legendreK k)) : jacobiAm k u ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by linarith [(ham u hu).1, Real.pi_pos], (ham u hu).2.le⟩
    exact (Real.strictMono_jacobiAm k).injective (Real.injOn_sin (hmem x hx) (hmem y hy)
      (by simpa only [Real.jacobiSn_def] using hxy'))
  · have hF : lameTypeFactor k s c d z ≠ 0 := by
      rw [lameTypeFactor_def]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> split_ifs <;>
        first | exact one_ne_zero | exact (hsn z hz).ne' | exact (hcn z hz).ne' |
          exact (Real.jacobiDn_pos hk z).ne'
    exact (mul_eq_zero.1 (hE z)).resolve_left hF

/-- For `k² < 1` and real `ν`, `h`, the function `sn^s cn^c dn^d P(sn²)` solves Lamé's equation
`w'' + (h − ν(ν + 1) k² sn²) w = 0` on `ℝ` if and only if `P` is an eigenvector of
`lamePolynomialOperator ν k s c d` with eigenvalue `h`, or `P = 0`. -/
theorem isHillSolution_lameTypeFactor_mul_eval_iff {k : ℝ} (hk : k ^ 2 < 1) (ν h : ℝ)
    (s c d : Bool) (P : ℝ[X]) :
    IsHillSolution (lamePotential ν k) h
        (fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) ↔
      lamePolynomialOperator ν k s c d P = h • P := by
  constructor
  · intro hw
    have heq := ((isHillSolution_ofReal_iff h
      fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)).1 hw).2
    refine (sub_eq_zero.1 (eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero hk
      (s := s) (c := c) (d := d) fun z ↦ ?_)).symm
    rw [← lame_jacobi_form_eq_lameTypeFactor_mul_eval hk ν h s c d P z]
    exact heq z
  · intro hP
    refine isHillSolution_of_hasDerivAt (continuous_lamePotential ν k)
      (v := fun x ↦ ((deriv (fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) x :
        ℝ) : ℂ))
      (fun x ↦ HasDerivAt.ofReal_comp
        (differentiable_lameTypeFactor_mul_eval hk s c d P x).hasDerivAt)
      (fun x ↦ ?_)
    refine (HasDerivAt.ofReal_comp
      (hasDerivAt_deriv_lameTypeFactor_mul_eval hk ν h s c d P x)).congr_deriv ?_
    rw [hP, sub_self, eval_zero, mul_zero, zero_sub]
    push_cast
    ring

/-- For `k² < 1`, `sn^s cn^c dn^d P(sn²)` is a Lamé polynomial of order `n` with eigenvalue `h`
if and only if `2 deg P + s + c + d = n` and `P` is an eigenvector of
`lamePolynomialOperator n k s c d` with eigenvalue `h`. -/
theorem isLamePolynomial_iff {k : ℝ} (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ} {s c d : Bool}
    {P : ℝ[X]} :
    IsLamePolynomial n k h s c d P ↔ 2 * P.natDegree + lameTypeDegree s c d = n ∧
      Module.End.HasEigenvector (lamePolynomialOperator n k s c d) h P := by
  rw [IsLamePolynomial, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    isHillSolution_lameTypeFactor_mul_eval_iff hk]
  tauto

/-- For `k² < 1`, choosing a Lamé polynomial of order `n` and type `(s, c, d)` for each
eigenvalue gives a linearly independent family in the polynomials of degree
`< (n − s − c − d)/2 + 1`. -/
private theorem linearIndependent_isLamePolynomial {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ)
    (s c d : Bool) :
    ∃ v : {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P} →
        degreeLT ℝ ((n - lameTypeDegree s c d) / 2 + 1),
      LinearIndependent ℝ v := by
  choose P hP using fun h : {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P} ↦ h.property
  have hmem (h) : P h ∈ degreeLT ℝ ((n - lameTypeDegree s c d) / 2 + 1) := by
    have hdeg := ((isLamePolynomial_iff hk).1 (hP h)).1
    refine mem_degreeLT.2 (degree_le_natDegree.trans_lt ?_)
    exact_mod_cast (by omega : (P h).natDegree < (n - lameTypeDegree s c d) / 2 + 1)
  refine ⟨fun h ↦ ⟨P h, hmem h⟩, LinearIndependent.of_comp (Submodule.subtype _) ?_⟩
  exact Module.End.eigenvectors_linearIndependent (lamePolynomialOperator n k s c d) _ P
    fun h ↦ ((isLamePolynomial_iff hk).1 (hP h)).2

/-- For `k² < 1`, only finitely many `h` admit a Lamé polynomial of order `n` and type
`(s, c, d)`. -/
theorem finite_setOf_isLamePolynomial {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) (s c d : Bool) :
    {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}.Finite := by
  obtain ⟨v, hv⟩ := linearIndependent_isLamePolynomial hk n s c d
  exact Set.finite_coe_iff.1 hv.finite

/-- For `k² < 1`, at most `(n − s − c − d)/2 + 1` values `h` admit a Lamé polynomial of order
`n` and type `(s, c, d)`: the polynomial parts are eigenvectors of
`lamePolynomialOperator n k s c d` of degree `(n − s − c − d)/2`. -/
theorem ncard_setOf_isLamePolynomial_le {k : ℝ} (hk : k ^ 2 < 1) (n : ℕ) (s c d : Bool) :
    {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}.ncard ≤ (n - lameTypeDegree s c d) / 2 + 1 := by
  obtain ⟨v, hv⟩ := linearIndependent_isLamePolynomial hk n s c d
  let := @Fintype.ofFinite _ hv.finite
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine hv.fintype_card_le_finrank.trans_eq ?_
  rw [Module.finrank_eq_card_basis (degreeLT.basis ℝ _), Fintype.card_fin]

/-- The type factor `sn^s cn^c dn^d` is a Lamé polynomial of order `s + c + d`, with `P = 1` and
eigenvalue `s(1 + k²) + c + d k² + 2sc + 2sd k²` (Whittaker–Watson §23.2). -/
theorem isLamePolynomial_one {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool) :
    IsLamePolynomial (lameTypeDegree s c d) k
      (s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
        2 * s.toNat * d.toNat * k ^ 2) s c d 1 := by
  rw [isLamePolynomial_iff hk, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    lamePolynomialOperator_apply]
  refine ⟨by simp, ?_, one_ne_zero⟩
  simp [smul_eq_C_mul]

/-- `sn` is a Lamé polynomial of order `1` with eigenvalue `1 + k²`. -/
theorem isLamePolynomial_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) :
    IsLamePolynomial 1 k (1 + k ^ 2) true false false 1 := by
  simpa [lameTypeDegree_def] using isLamePolynomial_one hk true false false

/-- `cn` is a Lamé polynomial of order `1` with eigenvalue `1`. -/
theorem isLamePolynomial_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) :
    IsLamePolynomial 1 k 1 false true false 1 := by
  simpa [lameTypeDegree_def] using isLamePolynomial_one hk false true false

/-- `dn` is a Lamé polynomial of order `1` with eigenvalue `k²`. -/
theorem isLamePolynomial_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) :
    IsLamePolynomial 1 k (k ^ 2) false false true 1 := by
  simpa [lameTypeDegree_def] using isLamePolynomial_one hk false false true

/-! ### The eigenvalues of each type

In the variable `η = 1 − ξ = cn²` the operator `lamePolynomialOperator ν k s c d` is tridiagonal
on the monomials: the coefficient of `ηⁱ` in the image of `R(η)` is
`cᵢ rᵢ₋₁ + bᵢ rᵢ + aᵢ rᵢ₊₁` with

* `aᵢ = −2(1 − k²)(i + 1)(2i + 1 + 2c)`,
* `cᵢ = k² ((t + 2i − 2)(t + 2i − 1) − ν(ν + 1))`, `t = s + c + d`,

and a real diagonal `bᵢ`. For `ν = n = 2m + t` the entry `c_{m+1}` vanishes, so the polynomials of
degree at most `m` are invariant, and for `0 < k² < 1` the products `aᵢ₋₁ cᵢ`, `1 ≤ i ≤ m`, are
positive. The truncated matrix is then a Jacobi matrix with `m + 1` real simple eigenvalues
(Whittaker–Watson §23.41), and its eigenvectors are the Lamé polynomials of type `(s, c, d)`. The
passage between the operator and its matrix follows the one for Heun polynomials in
`TauCeti.Analysis.SpecialFunctions.Heun.Polynomial`. -/

section Count

open scoped Matrix

variable {ν k : ℝ} {s c d : Bool}

/-- The entries `aᵢ` above the diagonal of `lamePolynomialOperator` in the variable `1 − ξ`. -/
private def lameSuperdiag (k : ℝ) (c : Bool) (i : ℕ) : ℝ :=
  -2 * (1 - k ^ 2) * (i + 1) * (2 * i + 1 + 2 * c.toNat)

/-- The diagonal entries `bᵢ` of `lamePolynomialOperator` in the variable `1 − ξ`. -/
private def lameDiag (ν k : ℝ) (s c d : Bool) (i : ℕ) : ℝ :=
  -4 * (2 * k ^ 2 - 1) * i * (i - 1) +
    2 * ((1 + 2 * s.toNat) * (1 - k ^ 2) - (1 + 2 * c.toNat) * (2 * k ^ 2 - 1) -
      (1 + 2 * d.toNat) * k ^ 2) * i +
    (s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
      2 * s.toNat * d.toNat * k ^ 2) +
    (ν * (ν + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2

/-- The entries `cᵢ` below the diagonal of `lamePolynomialOperator` in the variable `1 − ξ`. -/
private def lameSubdiag (ν k : ℝ) (s c d : Bool) (i : ℕ) : ℝ :=
  k ^ 2 * ((lameTypeDegree s c d + 2 * i - 2) * (lameTypeDegree s c d + 2 * i - 1) - ν * (ν + 1))

/-- `lamePolynomialOperator` in the variable `η = 1 − ξ`, expanded in powers of `η`. -/
private theorem lamePolynomialOperator_comp_one_sub (R : ℝ[X]) :
    (lamePolynomialOperator ν k s c d (R.comp (1 - X))).comp (1 - X) =
      C (4 * k ^ 2) * (X ^ 3 * derivative (derivative R)) -
        C (4 * (2 * k ^ 2 - 1)) * (X ^ 2 * derivative (derivative R)) -
        C (4 * (1 - k ^ 2)) * (X ^ 1 * derivative (derivative R)) +
        C (2 * (3 + 2 * lameTypeDegree s c d) * k ^ 2) * (X ^ 2 * derivative R) +
        C (2 * ((1 + 2 * s.toNat) * (1 - k ^ 2) - (1 + 2 * c.toNat) * (2 * k ^ 2 - 1) -
          (1 + 2 * d.toNat) * k ^ 2)) * (X ^ 1 * derivative R) -
        C (2 * (1 + 2 * c.toNat) * (1 - k ^ 2)) * derivative R +
        C ((s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
          2 * s.toNat * d.toNat * k ^ 2) +
          (ν * (ν + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2) * R -
        C ((ν * (ν + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2) *
          (X ^ 1 * R) := by
  simp only [lamePolynomialOperator_apply, derivative_comp_one_sub_X, derivative_neg, neg_comp,
    mul_comp, sub_comp, add_comp, C_comp, X_comp, one_comp, ofNat_comp,
    comp_one_sub_X_comp_one_sub_X]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow, map_natCast,
    lameTypeDegree_def, Nat.cast_add]
  ring

/-- The constant coefficient of `lamePolynomialOperator` in the variable `1 − ξ`. -/
private theorem coeff_lamePolynomialOperator_comp_one_sub_zero (R : ℝ[X]) :
    ((lamePolynomialOperator ν k s c d (R.comp (1 - X))).comp (1 - X)).coeff 0 =
      lameDiag ν k s c d 0 * R.coeff 0 + lameSuperdiag k c 0 * R.coeff 1 := by
  rw [lamePolynomialOperator_comp_one_sub]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, lameDiag,
    lameSuperdiag]
  simp
  ring

/-- The coefficient of `ηⁱ⁺¹` in `lamePolynomialOperator` in the variable `η = 1 − ξ` is
`cᵢ₊₁ rᵢ + bᵢ₊₁ rᵢ₊₁ + aᵢ₊₁ rᵢ₊₂`. -/
private theorem coeff_lamePolynomialOperator_comp_one_sub_succ (R : ℝ[X]) (i : ℕ) :
    ((lamePolynomialOperator ν k s c d (R.comp (1 - X))).comp (1 - X)).coeff (i + 1) =
      lameSubdiag ν k s c d (i + 1) * R.coeff i + lameDiag ν k s c d (i + 1) * R.coeff (i + 1) +
        lameSuperdiag k c (i + 1) * R.coeff (i + 2) := by
  rw [lamePolynomialOperator_comp_one_sub]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, lameDiag,
    lameSuperdiag, lameSubdiag]
  rcases i with _ | _ | i
  · simp
    ring
  · simp
    ring
  · simp [show i + 1 + 1 + 1 - 3 = i by omega, show i + 1 + 1 + 1 - 2 = i + 1 by omega]
    ring

/-- For `ν = n = 2m + t` the entry `c_{m+1}` vanishes. -/
private theorem lameSubdiag_eq_zero {n m : ℕ} (hm : 2 * m + lameTypeDegree s c d = n) :
    lameSubdiag n k s c d (m + 1) = 0 := by
  rw [lameSubdiag, ← hm]
  push_cast
  ring

/-- For `k ≠ 0`, the entry `cᵢ₊₁ = k²((t + 2i)(t + 2i + 1) − n(n + 1))` vanishes only for
`2i + t = n`. -/
private theorem lameSubdiag_ne_zero (hk₀ : k ≠ 0) {n i : ℕ}
    (hi : 2 * i + lameTypeDegree s c d ≠ n) : lameSubdiag n k s c d (i + 1) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero 2 hk₀) fun h ↦ hi ?_
  have h' : ((2 * i + lameTypeDegree s c d : ℕ) - n : ℝ) *
      ((2 * i + lameTypeDegree s c d : ℕ) + n + 1) = 0 := by
    push_cast at h ⊢
    linear_combination h
  have hpos : (0 : ℝ) < (2 * i + lameTypeDegree s c d : ℕ) + n + 1 := by positivity
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hpos.ne')

/-- For `k ≠ 0`, `k² < 1` and `2i + t < n`, the product `aᵢ cᵢ₊₁` of opposite off-diagonal entries
is positive: both factors are negative. -/
private theorem lameSuperdiag_mul_lameSubdiag_pos (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {n i : ℕ}
    (hi : 2 * i + lameTypeDegree s c d < n) :
    0 < lameSuperdiag k c i * lameSubdiag n k s c d (i + 1) := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hu : ((2 * i + lameTypeDegree s c d : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hi
  refine mul_pos_of_neg_of_neg ?_ (mul_neg_of_pos_of_neg hk2 ?_)
  · have : 0 < (1 - k ^ 2) * (i + 1) * (2 * i + 1 + 2 * c.toNat) := by
      have : (0 : ℝ) < 1 - k ^ 2 := by linarith
      positivity
    rw [lameSuperdiag]
    linarith
  · push_cast at hu ⊢
    nlinarith [(by positivity : (0 : ℝ) ≤ lameTypeDegree s c d)]

/-- On the coefficients of a polynomial `R` of degree at most `m`, the Jacobi matrix of the entries
`aᵢ`, `bᵢ`, `cᵢ` acts as `lamePolynomialOperator` in the variable `1 − ξ`. -/
private theorem jacobiMatrix_mulVec_coeff {m : ℕ} {R : ℝ[X]} (hR : R.natDegree ≤ m)
    (i : Fin (m + 1)) :
    (jacobiMatrix (lameSuperdiag k c) (lameDiag ν k s c d) (lameSubdiag ν k s c d) (m + 1) *ᵥ
        fun j ↦ R.coeff j) i =
      ((lamePolynomialOperator ν k s c d (R.comp (1 - X))).comp (1 - X)).coeff i := by
  have hc : R.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨_ | j, hj⟩ := i
  · rw [jacobiMatrix_mulVec_apply_zero _ _ _ hc, coeff_lamePolynomialOperator_comp_one_sub_zero]
  · rw [jacobiMatrix_mulVec_apply_succ _ _ _ hc, coeff_lamePolynomialOperator_comp_one_sub_succ]

/-- For `n = 2m + t`, `lamePolynomialOperator n k s c d` in the variable `1 − ξ` maps polynomials
of degree at most `m` to polynomials of degree at most `m`. -/
private theorem natDegree_lamePolynomialOperator_comp_one_sub_le {n m : ℕ}
    (hm : 2 * m + lameTypeDegree s c d = n) {R : ℝ[X]} (hR : R.natDegree ≤ m) :
    ((lamePolynomialOperator n k s c d (R.comp (1 - X))).comp (1 - X)).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [coeff_lamePolynomialOperator_comp_one_sub_succ,
    coeff_eq_zero_of_natDegree_lt (show R.natDegree < i + 1 by omega),
    coeff_eq_zero_of_natDegree_lt (show R.natDegree < i + 2 by omega)]
  rcases (show i = m ∨ m < i by omega) with rfl | hi
  · rw [lameSubdiag_eq_zero hm]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (show R.natDegree < i by omega)]
    ring

/-- An eigenvalue `e` of the truncated Jacobi matrix is an eigenvalue of
`lamePolynomialOperator n k s c d` with a nonzero eigenvector of degree at most `m`. -/
private theorem exists_lamePolynomialOperator_eq_smul {n m : ℕ}
    (hm : 2 * m + lameTypeDegree s c d = n) {e : ℝ}
    (he : (jacobiMatrix (lameSuperdiag k c) (lameDiag n k s c d) (lameSubdiag n k s c d)
      (m + 1)).charpoly.eval e = 0) :
    ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree ≤ m ∧ lamePolynomialOperator n k s c d P = e • P := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at he
  obtain ⟨v, hv, hJv⟩ := he
  set R : ℝ[X] := ∑ j : Fin (m + 1), C (v j) * X ^ (j : ℕ) with hR
  have hdeg : R.natDegree ≤ m := by
    rw [hR]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
    omega
  have hcoeff : (fun j : Fin (m + 1) ↦ R.coeff j) = v :=
    funext fun i ↦ by simp [hR, Fin.val_inj]
  -- The eigenvector equation `J v = e v` is `E R = e R` for the operator `E` in the variable
  -- `1 − ξ`, coefficient by coefficient.
  have hE : (lamePolynomialOperator n k s c d (R.comp (1 - X))).comp (1 - X) = C e * R := by
    ext i
    rcases le_or_gt i m with hi | hi
    · have := congrFun hJv ⟨i, by omega⟩
      rw [Matrix.sub_mulVec, ← hcoeff, Pi.sub_apply, jacobiMatrix_mulVec_coeff hdeg] at this
      simp only [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at this
      rw [coeff_C_mul]
      linear_combination -this
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt
          ((natDegree_lamePolynomialOperator_comp_one_sub_le hm hdeg).trans_lt hi), mul_zero]
  refine ⟨R.comp (1 - X), fun h0 ↦ hv ?_, natDegree_comp_one_sub_X.trans_le hdeg, ?_⟩
  · rw [← hcoeff, ← comp_one_sub_X_comp_one_sub_X R, h0, zero_comp]
    exact funext fun _ ↦ coeff_zero _
  · rw [← comp_one_sub_X_comp_one_sub_X (lamePolynomialOperator n k s c d _), hE, mul_comp,
      C_comp, smul_eq_C_mul]

/-- For `k ≠ 0`, every nonzero polynomial eigenvector `P` of `lamePolynomialOperator n k s c d`
has `2 deg P + s + c + d = n`. -/
theorem two_mul_natDegree_add_lameTypeDegree_of_lamePolynomialOperator_eq (hk₀ : k ≠ 0)
    {n : ℕ} {h : ℝ} {P : ℝ[X]} (hP : P ≠ 0) (hL : lamePolynomialOperator n k s c d P = h • P) :
    2 * P.natDegree + lameTypeDegree s c d = n := by
  -- In the variable `1 − ξ`, compare the coefficients of `(1 − ξ)^{deg P + 1}`.
  have hE : (lamePolynomialOperator n k s c d ((P.comp (1 - X)).comp (1 - X))).comp (1 - X) =
      C h * P.comp (1 - X) := by
    rw [comp_one_sub_X_comp_one_sub_X, hL, smul_eq_C_mul, mul_comp, C_comp]
  have hR : (P.comp (1 - X)).natDegree = P.natDegree := natDegree_comp_one_sub_X
  have hc := congrArg (fun Q ↦ Q.coeff (P.natDegree + 1)) hE
  simp only [← hR, coeff_lamePolynomialOperator_comp_one_sub_succ, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (lt_add_one _),
    coeff_eq_zero_of_natDegree_lt (show (P.comp (1 - X)).natDegree <
      (P.comp (1 - X)).natDegree + 2 by omega), mul_zero, add_zero] at hc
  have hlc : (P.comp (1 - X)).coeff (P.comp (1 - X)).natDegree ≠ 0 := by
    rw [coeff_natDegree, leadingCoeff_ne_zero]
    exact fun h0 ↦ hP (by rw [← comp_one_sub_X_comp_one_sub_X P, h0, zero_comp])
  by_contra hne
  exact lameSubdiag_ne_zero hk₀ (by rwa [hR]) ((mul_eq_zero.1 hc).resolve_right hlc)

/-- For `k ≠ 0` and `k² < 1`, `sn^s cn^c dn^d P(sn²)` is a Lamé polynomial of order `n` with
eigenvalue `h` if and only if `P` is an eigenvector of `lamePolynomialOperator n k s c d` with
eigenvalue `h`: the degree condition `2 deg P + s + c + d = n` is automatic. -/
theorem isLamePolynomial_iff_hasEigenvector (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ}
    {P : ℝ[X]} :
    IsLamePolynomial n k h s c d P ↔
      Module.End.HasEigenvector (lamePolynomialOperator n k s c d) h P := by
  rw [isLamePolynomial_iff hk, and_iff_right_iff_imp]
  intro hP
  exact two_mul_natDegree_add_lameTypeDegree_of_lamePolynomialOperator_eq hk₀ hP.2
    (Module.End.mem_eigenspace_iff.1 hP.1)

/-- **The eigenvalues of each type** (Whittaker–Watson §23.41; DLMF §29.12(i)): for `k ≠ 0`,
`k² < 1` and `n = 2m + s + c + d`, the values `h` for which Lamé's equation with `ν = n` has a Lamé
polynomial of type `(s, c, d)` are exactly `m + 1` distinct reals `e₀ < ⋯ < eₘ`. -/
theorem exists_strictMono_range_eq_setOf_isLamePolynomial (hk₀ : k ≠ 0) (hk : k ^ 2 < 1)
    {n m : ℕ} (hm : 2 * m + lameTypeDegree s c d = n) :
    ∃ e : Fin (m + 1) → ℝ, StrictMono e ∧
      Set.range e = {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P} := by
  have hB (i : ℕ) (hi₀ : 0 < i) (him : i < m + 1) :
      0 < lameSuperdiag k c (i - 1) * lameSubdiag n k s c d i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact lameSuperdiag_mul_lameSubdiag_pos hk₀ hk (by omega)
  obtain ⟨e, he, hp⟩ := exists_strictMono_monicThreeTerm_eq_prod (lameDiag n k s c d) _ hB
  refine ⟨e, he, Set.eq_of_subset_of_ncard_le ?_ ?_ (finite_setOf_isLamePolynomial hk n s c d)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, hP, -, hL⟩ := exists_lamePolynomialOperator_eq_smul (k := k) hm (e := e i) (by
      rw [charpoly_jacobiMatrix, hp, eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ _, by simp⟩)
    exact ⟨P, (isLamePolynomial_iff_hasEigenvector hk₀ hk).2
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hL, hP⟩)⟩
  · rw [Set.ncard_range_of_injective he.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (ncard_setOf_isLamePolynomial_le hk n s c d).trans_eq (by omega)

/-- **The number of eigenvalues of each type**: for `k ≠ 0`, `k² < 1` and `n = 2m + s + c + d`,
exactly `m + 1` values `h` admit a Lamé polynomial of order `n` and type `(s, c, d)`. -/
theorem ncard_setOf_isLamePolynomial (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {n m : ℕ}
    (hm : 2 * m + lameTypeDegree s c d = n) :
    {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}.ncard = m + 1 := by
  obtain ⟨e, he, hrange⟩ := exists_strictMono_range_eq_setOf_isLamePolynomial hk₀ hk hm
  rw [← hrange, Set.ncard_range_of_injective he.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **A Lamé polynomial is unique up to a factor**: for `k ≠ 0` and `k² < 1`, two Lamé polynomials
of the same order, type and eigenvalue have proportional polynomial parts. -/
theorem IsLamePolynomial.exists_eq_smul (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ}
    {P Q : ℝ[X]} (hP : IsLamePolynomial n k h s c d P) (hQ : IsLamePolynomial n k h s c d Q) :
    ∃ a : ℝ, Q = a • P := by
  have hLP := Module.End.mem_eigenspace_iff.1 ((isLamePolynomial_iff hk).1 hP).2.1
  have hLQ := Module.End.mem_eigenspace_iff.1 ((isLamePolynomial_iff hk).1 hQ).2.1
  have hdeg : Q.natDegree = P.natDegree := by
    have := hP.two_mul_natDegree_add_lameTypeDegree
    have := hQ.two_mul_natDegree_add_lameTypeDegree
    omega
  have hPlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  -- `D = lc(Q) P − lc(P) Q` is an eigenvector of degree less than `deg P`, hence zero.
  set D := Q.leadingCoeff • P - P.leadingCoeff • Q
  have hLD : lamePolynomialOperator n k s c d D = h • D := by
    simp only [D, map_sub, map_smul, hLP, hLQ, smul_sub, smul_comm h]
  have hD : D = 0 := by
    by_contra hD
    have hDdeg := two_mul_natDegree_add_lameTypeDegree_of_lamePolynomialOperator_eq hk₀ hD hLD
    have hDdeg' : D.natDegree = P.natDegree := by
      have := hP.two_mul_natDegree_add_lameTypeDegree
      omega
    refine hD (leadingCoeff_eq_zero.1 ?_)
    rw [leadingCoeff, hDdeg']
    simp only [D, coeff_sub, smul_eq_C_mul, coeff_C_mul]
    rw [coeff_natDegree, ← hdeg, coeff_natDegree]
    ring
  refine ⟨Q.leadingCoeff / P.leadingCoeff, ?_⟩
  rw [div_eq_inv_mul, mul_smul, sub_eq_zero.1 hD, smul_smul, inv_mul_cancel₀ hPlc, one_smul]

end Count

end TauCeti
