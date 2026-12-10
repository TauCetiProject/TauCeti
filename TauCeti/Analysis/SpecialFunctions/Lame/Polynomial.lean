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
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic.ComputeDegree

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
* `TauCeti.isLamePolynomial_one`: for each type, `sn^s cn^c dn^d` itself is a Lamé polynomial of
  order `s + c + d`, with eigenvalue `h₀`. For `n = 1` these are `sn`, `cn`, `dn` with
  `h = 1 + k², 1, k²` (`isLamePolynomial_jacobiSn`, `isLamePolynomial_jacobiCn`,
  `isLamePolynomial_jacobiDn`).
* `TauCeti.lameTypeFactor_neg`, `TauCeti.lameTypeFactor_two_mul_legendreK_sub`: the type factor is
  even or odd in `z` according to `s`, and even or odd about `K = legendreK k` according to `c`.
* `TauCeti.IsLamePolynomial.type_eq`, `TauCeti.disjoint_setOf_isLamePolynomial`: for `k ≠ 0` and
  `k² < 1`, Lamé polynomials of the same order and eigenvalue have the same type, so the
  eigenvalues of the eight types are pairwise disjoint (Whittaker–Watson §23.47).

## Implementation notes

For the type uniqueness, let `u = sn^s cn^c dn^d P(sn²)` and `w = sn^s' cn^c' dn^d' P'(sn²)` be
Lamé polynomials of order `n` with the same eigenvalue, and `U = ξ^s (1 - ξ)^c (1 - k²ξ)^d P²`,
`V` likewise, so that `u² = U(sn²)` and `u u' = sn cn dn U'(sn²)`. Their constant Wronskian
`W = u w' - u' w` then satisfies `W² U V = ξ(1 - ξ)(1 - k²ξ) (U V' - U' V)²` as polynomials. For
`k ≠ 0` the left side has degree `2n` unless `W = 0`, and the right side has odd degree, so
`W = 0` and `w` is a multiple of `u`. Comparing the behaviour of `u` and `w` under `z ↦ -z` and
`z ↦ 2K - z` gives `s = s'` and `c = c'`, and `d = d'` follows from `2 deg P + s + c + d = n`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §§23.2, 23.21–23.24, 23.41
  and 23.47.
* G. Dassios, *Ellipsoidal Harmonics*, Cambridge University Press, 2012, §3.5, Lemma 3.3.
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

/-! ### Lamé polynomials of different types have different eigenvalues -/

/-- Under `z ↦ -z` the type factor `sn^s cn^c dn^d` is multiplied by `(-1)^s`. -/
theorem lameTypeFactor_neg (k : ℝ) (s c d : Bool) (z : ℝ) :
    lameTypeFactor k s c d (-z) = (if s then -1 else 1) * lameTypeFactor k s c d z := by
  cases s <;>
    simp [lameTypeFactor_def, Real.jacobiSn_neg, Real.jacobiCn_neg, Real.jacobiDn_neg]

/-- For `k² < 1`, under the reflection `z ↦ 2K - z` about `K = legendreK k` the type factor
`sn^s cn^c dn^d` is multiplied by `(-1)^c`. -/
theorem lameTypeFactor_two_mul_legendreK_sub {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool) (z : ℝ) :
    lameTypeFactor k s c d (2 * legendreK k - z) =
      (if c then -1 else 1) * lameTypeFactor k s c d z := by
  have hsn : jacobiSn k (2 * legendreK k - z) = jacobiSn k z := by
    rw [sub_eq_neg_add, Real.jacobiSn_antiperiodic hk, Real.jacobiSn_neg, neg_neg]
  have hcn : jacobiCn k (2 * legendreK k - z) = -jacobiCn k z := by
    rw [sub_eq_neg_add, Real.jacobiCn_antiperiodic hk, Real.jacobiCn_neg]
  have hdn : jacobiDn k (2 * legendreK k - z) = jacobiDn k z := by
    rw [sub_eq_neg_add, Real.jacobiDn_periodic hk, Real.jacobiDn_neg]
  cases s <;> cases c <;> cases d <;> simp [lameTypeFactor_def, hsn, hcn, hdn]

/-- The polynomial `ξ^s (1 - ξ)^c (1 - k²ξ)^d`, whose value at `ξ = sn² z` is the square of the
type factor `sn^s cn^c dn^d` at `z`. -/
private def typeFactorSq (k : ℝ) (s c d : Bool) : ℝ[X] :=
  (if s then X else 1) * (if c then 1 - X else 1) * (if d then 1 - C (k ^ 2) * X else 1)

private theorem lameTypeFactor_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (s c d : Bool) (z : ℝ) :
    lameTypeFactor k s c d z ^ 2 = (typeFactorSq k s c d).eval (jacobiSn k z ^ 2) := by
  have hcn : jacobiCn k z ^ 2 = 1 - jacobiSn k z ^ 2 := by
    linear_combination Real.jacobiSn_sq_add_jacobiCn_sq k z
  have hdn : jacobiDn k z ^ 2 = 1 - k ^ 2 * jacobiSn k z ^ 2 := by
    linear_combination Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk z
  cases s <;> cases c <;> cases d <;>
    simp [lameTypeFactor_def, typeFactorSq, mul_pow, hcn, hdn]

private theorem typeFactorSq_ne_zero (k : ℝ) (s c d : Bool) : typeFactorSq k s c d ≠ 0 := by
  have h₁ : (1 - X : ℝ[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
  have h₂ : (1 - C (k ^ 2) * X : ℝ[X]) ≠ 0 := fun h ↦ by simpa using congrArg (eval 0) h
  rw [typeFactorSq]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> split_ifs <;>
    first | exact one_ne_zero | exact X_ne_zero | exact h₁ | exact h₂

private theorem natDegree_typeFactorSq {k : ℝ} (hk₀ : k ≠ 0) (s c d : Bool) :
    (typeFactorSq k s c d).natDegree = lameTypeDegree s c d := by
  have h₁ : (1 - X : ℝ[X]).natDegree = 1 := by compute_degree!
  have h₂ : (1 - C k ^ 2 * X : ℝ[X]).natDegree = 1 := by compute_degree!
  have h₁' : (1 - X : ℝ[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have h₂' : (1 - C k ^ 2 * X : ℝ[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  cases s <;> cases c <;> cases d <;>
    simp [typeFactorSq, lameTypeDegree_def, natDegree_mul, h₁, h₂, h₁', h₂', X_ne_zero]

/-- For `u = sn^s cn^c dn^d P(sn²)` and `U(ξ) = ξ^s (1 - ξ)^c (1 - k²ξ)^d P(ξ)²`, so that
`u² = U(sn²)`, the product `u u'` is `sn cn dn U'(sn²)`. -/
private theorem mul_deriv_lameTypeFactor_mul_eval {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool)
    (P : ℝ[X]) (z : ℝ) :
    lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) *
        deriv (fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) z =
      jacobiSn k z * (jacobiCn k z * jacobiDn k z) *
        (derivative (typeFactorSq k s c d * P ^ 2)).eval (jacobiSn k z ^ 2) := by
  set u := fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) with hu
  have h₁ : HasDerivAt (fun z ↦ u z ^ 2) (2 * u z * deriv u z) z := by
    simpa using (differentiable_lameTypeFactor_mul_eval hk s c d P z).hasDerivAt.fun_pow 2
  have hsq : (fun z ↦ u z ^ 2) =
      fun z ↦ (typeFactorSq k s c d * P ^ 2).eval (jacobiSn k z ^ 2) := by
    funext z
    rw [hu, eval_mul, eval_pow, ← lameTypeFactor_sq hk.le, mul_pow]
  rw [hsq] at h₁
  have h₂ := ((typeFactorSq k s c d * P ^ 2).hasDerivAt _).comp z
    (Real.hasDerivAt_jacobiSn_sq hk z)
  linear_combination (h₁.unique h₂) / 2

/-- For `k² < 1`, the solution `sn^s cn^c dn^d P(sn²)` of Lamé's equation attached to a nonzero
`P` is not identically zero. -/
private theorem ofReal_lameTypeFactor_mul_eval_ne_zero {k : ℝ} (hk : k ^ 2 < 1) {s c d : Bool}
    {P : ℝ[X]} (hP : P ≠ 0) :
    (fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) ≠ 0 := fun h ↦
  hP (eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero hk fun z ↦ by
    simpa using congrFun h z)

/-- Let `u = sn^s cn^c dn^d P(sn²)` and `w = sn^s' cn^c' dn^d' P'(sn²)` have constant
Wronskian `u w' - u' w = W`, and let `U = ξ^s (1 - ξ)^c (1 - k²ξ)^d P²` and `V` likewise, so
that `u² = U(sn²)` and `w² = V(sn²)`. Then `W² U V = ξ(1 - ξ)(1 - k²ξ) (U V' - U' V)²` as
polynomials. -/
private theorem C_sq_mul_mul_eq_typeFactorSq_mul_wronskian_sq {k : ℝ} (hk : k ^ 2 < 1)
    {s c d s' c' d' : Bool} {P P' : ℝ[X]} {W : ℝ}
    (hW : ∀ x, lameTypeFactor k s c d x * P.eval (jacobiSn k x ^ 2) *
        deriv (fun z ↦ lameTypeFactor k s' c' d' z * P'.eval (jacobiSn k z ^ 2)) x -
      deriv (fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) x *
        (lameTypeFactor k s' c' d' x * P'.eval (jacobiSn k x ^ 2)) = W) :
    C (W ^ 2) * (typeFactorSq k s c d * P ^ 2) * (typeFactorSq k s' c' d' * P' ^ 2) =
      typeFactorSq k true true true *
        wronskian (typeFactorSq k s c d * P ^ 2) (typeFactorSq k s' c' d' * P' ^ 2) ^ 2 := by
  set u := fun z ↦ lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) with hu
  set w := fun z ↦ lameTypeFactor k s' c' d' z * P'.eval (jacobiSn k z ^ 2) with hw
  set U := typeFactorSq k s c d * P ^ 2 with hU
  set V := typeFactorSq k s' c' d' * P' ^ 2 with hV
  refine sub_eq_zero.1 (eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero hk
    (s := false) (c := false) (d := false) fun z ↦ ?_)
  have hUz : U.eval (jacobiSn k z ^ 2) = u z ^ 2 := by
    rw [hU, eval_mul, eval_pow, ← lameTypeFactor_sq hk.le, hu, mul_pow]
  have hVz : V.eval (jacobiSn k z ^ 2) = w z ^ 2 := by
    rw [hV, eval_mul, eval_pow, ← lameTypeFactor_sq hk.le, hw, mul_pow]
  have hΦ := lameTypeFactor_sq hk.le true true true z
  have hA : u z * deriv u z = jacobiSn k z * (jacobiCn k z * jacobiDn k z) *
      (derivative U).eval (jacobiSn k z ^ 2) :=
    mul_deriv_lameTypeFactor_mul_eval hk s c d P z
  have hB : w z * deriv w z = jacobiSn k z * (jacobiCn k z * jacobiDn k z) *
      (derivative V).eval (jacobiSn k z ^ 2) :=
    mul_deriv_lameTypeFactor_mul_eval hk s' c' d' P' z
  have hWz : u z * deriv w z - deriv u z * w z = W := hW z
  simp only [lameTypeFactor_def, Bool.false_eq_true, ↓reduceIte, one_mul, eval_sub, eval_mul,
    eval_C, eval_pow, wronskian, hUz, hVz] at hΦ ⊢
  rw [← hΦ]
  clear_value u w U V
  -- `E = sn cn dn (U V' - U' V)(sn²)` equals `u w W` by `hA`, `hB` and `hWz`.
  set E := jacobiSn k z * (jacobiCn k z * jacobiDn k z) *
    (u z ^ 2 * (derivative V).eval (jacobiSn k z ^ 2) -
      (derivative U).eval (jacobiSn k z ^ 2) * w z ^ 2)
  linear_combination (E + u z * w z * W) * (u z ^ 2 * hB - w z ^ 2 * hA - u z * w z * hWz)

/-- For `k ≠ 0`, if `W² U V = ξ(1 - ξ)(1 - k²ξ) G²` for nonzero polynomials `U`, `V` of the same
degree, then `W = 0`: otherwise the left side has even degree and the right side odd degree. -/
private theorem eq_zero_of_C_sq_mul_mul_eq {k : ℝ} (hk₀ : k ≠ 0) {U V G : ℝ[X]} {W : ℝ}
    (hU : U ≠ 0) (hV : V ≠ 0) (hUV : U.natDegree = V.natDegree)
    (h : C (W ^ 2) * U * V = typeFactorSq k true true true * G ^ 2) : W = 0 := by
  by_contra hW
  have hC : C (W ^ 2) ≠ 0 := C_ne_zero.2 (pow_ne_zero 2 hW)
  have hG : G ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, mul_zero] at h
    exact mul_ne_zero (mul_ne_zero hC hU) hV h
  have hdeg := congrArg natDegree h
  rw [natDegree_mul (mul_ne_zero hC hU) hV, natDegree_mul hC hU, natDegree_C,
    natDegree_mul (typeFactorSq_ne_zero k true true true) (pow_ne_zero 2 hG), natDegree_pow,
    natDegree_typeFactorSq hk₀, lameTypeDegree_scd, hUV] at hdeg
  omega

/-- For `k ≠ 0` and `k² < 1`, two Lamé polynomials of the same order and eigenvalue are
proportional as solutions of Lamé's equation. -/
private theorem exists_ofReal_lameTypeFactor_mul_eval_eq_smul {k : ℝ} (hk₀ : k ≠ 0)
    (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ} {s c d s' c' d' : Bool} {P P' : ℝ[X]}
    (hP : IsLamePolynomial n k h s c d P) (hP' : IsLamePolynomial n k h s' c' d' P') :
    ∃ κ : ℂ, (fun z ↦ ((lameTypeFactor k s' c' d' z * P'.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) =
      κ • fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ) := by
  have hderiv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
      deriv (fun z ↦ (f z : ℂ)) x = deriv f x :=
    (hf x).hasDerivAt.ofReal_comp.deriv
  have hud := differentiable_lameTypeFactor_mul_eval hk s c d P
  have hwd := differentiable_lameTypeFactor_mul_eval hk s' c' d' P'
  have hW (x : ℝ) := hP.isHillSolution.wronskian_eq hP'.isHillSolution x 0
  simp only [hderiv hud, hderiv hwd] at hW
  norm_cast at hW
  have hdeg {s c d : Bool} {P : ℝ[X]} (hP : IsLamePolynomial n k h s c d P) :
      (typeFactorSq k s c d * P ^ 2).natDegree = n := by
    rw [natDegree_mul (typeFactorSq_ne_zero k s c d) (pow_ne_zero 2 hP.ne_zero),
      natDegree_pow, natDegree_typeFactorSq hk₀, ← hP.two_mul_natDegree_add_lameTypeDegree]
    ring
  have hW0 := eq_zero_of_C_sq_mul_mul_eq hk₀
    (mul_ne_zero (typeFactorSq_ne_zero k s c d) (pow_ne_zero 2 hP.ne_zero))
    (mul_ne_zero (typeFactorSq_ne_zero k s' c' d') (pow_ne_zero 2 hP'.ne_zero))
    ((hdeg hP).trans (hdeg hP').symm) (C_sq_mul_mul_eq_typeFactorSq_mul_wronskian_sq hk hW)
  refine hP.isHillSolution.exists_eq_smul_of_wronskian_eq_zero (continuous_lamePotential _ _)
    hP'.isHillSolution (ofReal_lameTypeFactor_mul_eval_ne_zero hk hP.ne_zero) ?_
  rw [hderiv hud, hderiv hwd]
  exact_mod_cast hW0

/-- If `w = κ u` is nonzero and `u ∘ f = a u`, `w ∘ f = b w`, then `a = b`. -/
private theorem eq_of_forall_comp_eq_mul {u w : ℝ → ℂ} {κ a b : ℂ} {f : ℝ → ℝ}
    (hw : w = κ • u) (hw0 : w ≠ 0) (hu : ∀ z, u (f z) = a * u z)
    (hwf : ∀ z, w (f z) = b * w z) : a = b := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hw0
  have h₁ := hwf z
  rw [hw] at h₁ hz
  simp only [Pi.smul_apply, smul_eq_mul, hu z, Pi.zero_apply] at h₁ hz
  exact mul_right_cancel₀ hz (by linear_combination h₁)

/-- **A Lamé eigenvalue has Lamé polynomials of one type only.** For `k ≠ 0` and `k² < 1`, if
`sn^s cn^c dn^d P(sn²)` and `sn^s' cn^c' dn^d' P'(sn²)` are Lamé polynomials of the same order
`n` with the same eigenvalue `h`, then they have the same type (Whittaker–Watson §23.47; Dassios,
Lemma 3.3). The hypothesis `k ≠ 0` is needed: at `k = 0` the Lamé polynomials `cn = cos` and
`sn = sin` of order `1` both have eigenvalue `1`. -/
theorem IsLamePolynomial.type_eq {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ}
    {s c d s' c' d' : Bool} {P P' : ℝ[X]} (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n k h s' c' d' P') : s = s' ∧ c = c' ∧ d = d' := by
  obtain ⟨κ, hκ⟩ := exists_ofReal_lameTypeFactor_mul_eval_eq_smul hk₀ hk hP hP'
  have hw0 := ofReal_lameTypeFactor_mul_eval_ne_zero hk (s := s') (c := c') (d := d')
    hP'.ne_zero
  have hneg {s c d : Bool} {P : ℝ[X]} (z : ℝ) :
      ((lameTypeFactor k s c d (-z) * P.eval (jacobiSn k (-z) ^ 2) : ℝ) : ℂ) =
        (if s then -1 else 1) *
          ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ) := by
    rw [lameTypeFactor_neg, Real.jacobiSn_neg, neg_sq]
    split_ifs <;> push_cast <;> ring
  have hrefl {s c d : Bool} {P : ℝ[X]} (z : ℝ) :
      ((lameTypeFactor k s c d (2 * legendreK k - z) *
          P.eval (jacobiSn k (2 * legendreK k - z) ^ 2) : ℝ) : ℂ) =
        (if c then -1 else 1) *
          ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ) := by
    rw [lameTypeFactor_two_mul_legendreK_sub hk, sub_eq_neg_add, Real.jacobiSn_antiperiodic hk,
      Real.jacobiSn_neg, neg_neg]
    split_ifs <;> push_cast <;> ring
  have hs := eq_of_forall_comp_eq_mul (f := Neg.neg) hκ hw0 (fun z ↦ hneg z) (fun z ↦ hneg z)
  have hc := eq_of_forall_comp_eq_mul (f := (2 * legendreK k - ·)) hκ hw0 (fun z ↦ hrefl z)
    (fun z ↦ hrefl z)
  have hs' : s = s' := by revert hs; cases s <;> cases s' <;> norm_num
  have hc' : c = c' := by revert hc; cases c <;> cases c' <;> norm_num
  subst hs' hc'
  have hn := hP.two_mul_natDegree_add_lameTypeDegree
  have hn' := hP'.two_mul_natDegree_add_lameTypeDegree
  rw [lameTypeDegree_def] at hn hn'
  refine ⟨rfl, rfl, ?_⟩
  cases d <;> cases d' <;> simp at hn hn' ⊢ <;> omega

/-- For `k ≠ 0` and `k² < 1`, Lamé polynomials of order `n` of two different types have
disjoint sets of eigenvalues. -/
theorem disjoint_setOf_isLamePolynomial {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ)
    {s c d s' c' d' : Bool} (hne : (s, c, d) ≠ (s', c', d')) :
    Disjoint {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}
      {h : ℝ | ∃ P, IsLamePolynomial n k h s' c' d' P} := by
  refine Set.disjoint_left.2 fun h ⟨P, hP⟩ ⟨P', hP'⟩ ↦ hne ?_
  obtain ⟨rfl, rfl, rfl⟩ := hP.type_eq hk₀ hk hP'
  rfl

end TauCeti
