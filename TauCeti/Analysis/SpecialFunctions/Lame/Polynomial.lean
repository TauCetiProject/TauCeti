/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.SpecialFunctions.Lame.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Comp.OneSubX
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.Operator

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
* `TauCeti.lameTypeFactor_pos`: for `k² < 1` the type factor is positive on `(0, K)`.
* `TauCeti.isLamePolynomial_iff`: a Lamé polynomial of type `(s, c, d)` is an eigenvector of
  `L` with eigenvalue `h` and degree `(n − s − c − d)/2`, and conversely.
* `TauCeti.IsLamePolynomial.hasEigenvector`: the direct implication holds for every real `k`,
  because for `k² ≥ 1` there is no Lamé polynomial of positive order
  (`TauCeti.not_isLamePolynomial_of_one_le_sq`).
* `TauCeti.finite_setOf_isLamePolynomial`, `TauCeti.ncard_setOf_isLamePolynomial_le`: for `k² < 1`
  and each type there are at most `(n − s − c − d)/2 + 1` eigenvalues `h` with a Lamé polynomial
  of that type.
* `TauCeti.isLamePolynomial_iff_hasEigenvector`: for `k ≠ 0` and `k² < 1`, the degree condition
  is automatic, so the Lamé polynomials of type `(s, c, d)` are exactly the polynomial eigenvectors
  of `L`.
* `TauCeti.exists_strictMono_range_eq_setOf_isLamePolynomial`,
  `TauCeti.ncard_setOf_isLamePolynomial`: for `k ≠ 0`, `k² < 1` and `n = 2m + s + c + d` there are
  exactly `m + 1` such distinct values `h ∈ ℝ`, enumerated in increasing order.
* `TauCeti.coeff_zero_lamePolynomialOperator`, `TauCeti.coeff_succ_lamePolynomialOperator`: the
  operator `L = lamePolynomialOperator ν k s c d` acts on coefficients by a three-term recurrence.
* `TauCeti.coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator`: an eigenvector of `L` does
  not vanish at `0`.
* `TauCeti.exists_eq_smul_of_hasEigenvector_lamePolynomialOperator`: each eigenvector of `L` spans
  its eigenspace.
* `TauCeti.IsLamePolynomial.exists_eq_smul`: for `k² < 1`, the Lamé polynomial of a
  given order, type and eigenvalue is unique up to a factor.
* `TauCeti.isLamePolynomial_one`: for each type, `sn^s cn^c dn^d` itself is a Lamé polynomial of
  order `s + c + d`, with eigenvalue `h₀`. For `n = 1` these are `sn`, `cn`, `dn` with
  `h = 1 + k², 1, k²` (`isLamePolynomial_jacobiSn`, `isLamePolynomial_jacobiCn`,
  `isLamePolynomial_jacobiDn`).
* `TauCeti.lameTypeFactor_neg`, `TauCeti.lameTypeFactor_two_mul_legendreK_sub`: the type factor is
  even or odd in `z` according to `s`, and even or odd about `K = legendreK k` according to `c`.
* `TauCeti.lameTypeFactor_mul_eval_neg`, `TauCeti.lameTypeFactor_mul_eval_two_mul_legendreK_sub`,
  `TauCeti.lameTypeFactor_mul_eval_add_two_mul_legendreK`: hence `sn^s cn^c dn^d P(sn²)` is even
  or odd according to `s`, even or odd about `K` according to `c`, and has period or antiperiod
  `2K` according to whether `s = c`.
* `TauCeti.IsLamePolynomial.type_eq`, `TauCeti.disjoint_setOf_isLamePolynomial`: for `k ≠ 0` and
  `k² < 1`, Lamé polynomials of the same order and eigenvalue have the same type, so the
  eigenvalues of the eight types are pairwise disjoint (Whittaker–Watson §23.47).
* `TauCeti.ncard_setOf_exists_isLamePolynomial`,
  `TauCeti.exists_strictMono_range_eq_setOf_exists_isLamePolynomial`: for `k ≠ 0` and `k² < 1`,
  the Lamé polynomials of order `n`, over all eight types, have exactly `2n + 1` distinct
  eigenvalues.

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
open scoped Real Topology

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

/-- For `k ^ 2 < 1`, the type factor `sn^s cn^c dn^d` is positive on `(0, K)`. -/
theorem lameTypeFactor_pos {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool) {z : ℝ}
    (hz : z ∈ Ioo 0 (legendreK k)) : 0 < lameTypeFactor k s c d z := by
  have hsn := Real.jacobiSn_pos hk ⟨hz.1, by linarith [hz.2, Real.legendreK_pos hk]⟩
  have hcn := Real.jacobiCn_pos hk ⟨by linarith [hz.1, Real.legendreK_pos hk], hz.2⟩
  have hdn := Real.jacobiDn_pos hk z
  rw [lameTypeFactor_def]
  refine mul_pos (mul_pos ?_ ?_) ?_ <;> split_ifs <;> first | exact one_pos | assumption

/-- The number of factors `s + c + d` in the type factor `sn^s cn^c dn^d`. -/
def lameTypeDegree (s c d : Bool) : ℕ :=
  s.toNat + c.toNat + d.toNat

/-- The defining formula of `lameTypeDegree`. -/
theorem lameTypeDegree_def (s c d : Bool) :
    lameTypeDegree s c d = s.toNat + c.toNat + d.toNat := (rfl)

/-- The type `(1 − c, c, 0)` has one factor. -/
@[simp] theorem lameTypeDegree_not_self_false (c : Bool) : lameTypeDegree (!c) c false = 1 := by
  cases c <;> simp [lameTypeDegree_def]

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

/-! ### The operator on coefficients -/

/-- The operator `lamePolynomialOperator ν k s c d` expanded in powers of `X`, the form in which
its coefficients are read off. -/
private theorem lamePolynomialOperator_eq (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) :
    lamePolynomialOperator ν k s c d P =
      -C (4 * k ^ 2) * (X ^ 3 * derivative (derivative P)) +
        C (4 * (1 + k ^ 2)) * (X ^ 2 * derivative (derivative P)) -
        C 4 * (X ^ 1 * derivative (derivative P)) -
        C (2 * k ^ 2 * (3 + 2 * lameTypeDegree s c d)) * (X ^ 2 * derivative P) +
        C (2 * ((1 + 2 * (s.toNat : ℝ)) * (1 + k ^ 2) + (1 + 2 * (c.toNat : ℝ)) +
            (1 + 2 * (d.toNat : ℝ)) * k ^ 2)) *
          (X ^ 1 * derivative P) -
        C (2 * (1 + 2 * (s.toNat : ℝ))) * derivative P +
        C ((s.toNat : ℝ) * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
          2 * s.toNat * d.toNat * k ^ 2) * P +
        C ((ν * (ν + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2) *
          (X ^ 1 * P) := by
  rw [lamePolynomialOperator_apply, lameTypeDegree_def]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, Nat.cast_add]
  ring

/-- The constant coefficient of `L P`, for `L = lamePolynomialOperator ν k s c d`, is
`h₀ p₀ - 2(1 + 2s) p₁`, where `h₀ = s(1 + k²) + c + d k² + 2sc + 2sd k²`. -/
theorem coeff_zero_lamePolynomialOperator (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) :
    (lamePolynomialOperator ν k s c d P).coeff 0 =
      (s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
        2 * s.toNat * d.toNat * k ^ 2) * P.coeff 0 - 2 * (1 + 2 * s.toNat) * P.coeff 1 := by
  simp only [lamePolynomialOperator_eq, ← C_neg, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]
  simp
  ring

/-- The coefficient of `Xⁱ⁺¹` in `L P`, for `L = lamePolynomialOperator ν k s c d`, is
`(ν(ν + 1) - (2i + t)(2i + t + 1)) k² pᵢ + Bᵢ₊₁ pᵢ₊₁ - 2(i + 2)(2i + 3 + 2s) pᵢ₊₂` with
`t = s + c + d`, `Bⱼ = h₀ + 2j((2j - 1 + 2s)(1 + k²) + (1 + 2c) + (1 + 2d) k²)` and
`h₀ = s(1 + k²) + c + d k² + 2sc + 2sd k²`. -/
theorem coeff_succ_lamePolynomialOperator (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) (i : ℕ) :
    (lamePolynomialOperator ν k s c d P).coeff (i + 1) =
      (ν * (ν + 1) - (2 * i + lameTypeDegree s c d) * (2 * i + lameTypeDegree s c d + 1)) * k ^ 2 *
          P.coeff i +
        (s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
            2 * s.toNat * d.toNat * k ^ 2 +
          2 * (i + 1) * ((2 * i + 1 + 2 * s.toNat) * (1 + k ^ 2) + (1 + 2 * c.toNat) +
            (1 + 2 * d.toNat) * k ^ 2)) * P.coeff (i + 1) -
        2 * (i + 2) * (2 * i + 3 + 2 * s.toNat) * P.coeff (i + 2) := by
  simp only [lamePolynomialOperator_eq, ← C_neg, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]
  rcases i with _ | _ | i <;> grind

/-- An eigenvector of `lamePolynomialOperator ν k s c d` has a nonzero constant coefficient: the
three-term recurrence expresses every other coefficient by it. -/
theorem coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator {ν k h : ℝ} {s c d : Bool}
    {P : ℝ[X]} (hP : Module.End.HasEigenvector (lamePolynomialOperator ν k s c d) h P) :
    P.coeff 0 ≠ 0 := by
  intro h₀
  refine hP.2 (AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_))
  have hL (j : ℕ) : (lamePolynomialOperator ν k s c d P).coeff j = h * P.coeff j := by
    rw [hP.apply_eq_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  induction j using Nat.twoStepInduction with
  | zero => simpa using h₀
  | one =>
    have h₁ := hL 0
    rw [coeff_zero_lamePolynomialOperator, h₀, mul_zero, mul_zero, zero_sub, neg_eq_zero] at h₁
    exact (mul_eq_zero.1 h₁).resolve_left (by positivity)
  | more i hi hi' =>
    have h₂ := hL (i + 1)
    rw [coeff_zero] at hi hi' ⊢
    rw [coeff_succ_lamePolynomialOperator, hi, hi', mul_zero, mul_zero, mul_zero, add_zero,
      zero_sub, neg_eq_zero] at h₂
    exact (mul_eq_zero.1 h₂).resolve_left (by positivity)

/-- For any real order and modulus, each eigenvector of the Lamé polynomial operator spans its
eigenspace. The ratio of constant coefficients gives the scalar multiplier. -/
theorem exists_eq_smul_of_hasEigenvector_lamePolynomialOperator {ν k h : ℝ} {s c d : Bool}
    {P Q : ℝ[X]} (hv : Module.End.HasEigenvector (lamePolynomialOperator ν k s c d) h P)
    (hQ : Q ∈ Module.End.eigenspace (lamePolynomialOperator ν k s c d) h) :
    ∃ a : ℝ, Q = a • P := by
  have h₀ := coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator hv
  refine ⟨Q.coeff 0 / P.coeff 0, sub_eq_zero.1 (by_contra fun hne ↦ ?_)⟩
  refine coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator (ν := ν) (k := k) (h := h)
    (s := s) (c := c) (d := d) (Module.End.hasEigenvector_iff.2 ⟨?_, hne⟩) ?_
  · exact Submodule.sub_mem _ hQ (Submodule.smul_mem _ _ hv.1)
  · simp [smul_eq_C_mul, h₀]

/-! ### Lamé polynomials -/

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

/-- There are Lamé polynomials of order `n` and type `(s, c, d)` only if `s + c + d ≤ n` and
`n - s - c - d` is even. -/
theorem lameTypeDegree_le_and_even
    (hP : IsLamePolynomial n k h s c d P) :
    lameTypeDegree s c d ≤ n ∧ Even (n - lameTypeDegree s c d) := by
  have hn := hP.two_mul_natDegree_add_lameTypeDegree
  exact ⟨by omega, P.natDegree, by omega⟩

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

/-- A polynomial `E` with `sn^s cn^c dn^d E(sn²) = 0` on `ℝ` is zero, because `sn²` takes
infinitely many values on an interval `(0, ε)`, where the type factor does not vanish. For
`k² ≥ 1` this uses the junk values `sin`, `cos` of `sn`, `cn`. -/
private theorem eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero {k : ℝ} {s c d : Bool} {E : ℝ[X]}
    (hE : ∀ z, lameTypeFactor k s c d z * E.eval (jacobiSn k z ^ 2) = 0) : E = 0 := by
  obtain hk | hk := lt_or_ge (k ^ 2) 1
  · exact eq_zero_of_infinite_isRoot E (infinite_of_injOn_mapsTo (s := Ioo 0 (legendreK k))
      ((Real.strictMonoOn_jacobiSn_sq hk).injOn.mono Ioo_subset_Icc_self)
      (fun z hz ↦ (mul_eq_zero.1 (hE z)).resolve_left (lameTypeFactor_pos hk s c d hz).ne')
      (Ioo_infinite (Real.legendreK_pos hk)))
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), E.eval (Real.sin z ^ 2) = 0 := by
    have hpos : ∀ᶠ z in 𝓝 (0 : ℝ), 0 < 1 - k ^ 2 * Real.sin z ^ 2 :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos, nhdsWithin_le_nhds hpos] with z hz hz'
    have hs := Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
    have := Real.sqrt_pos.2 hz'
    have h1 := hE z
    simp only [lameTypeFactor_def, Real.jacobiDn_def, Real.jacobiSn_def, Real.jacobiCn_def,
      Real.jacobiAm_of_one_le_sq hk, id_eq] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by split_ifs <;> positivity)
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hmem {z : ℝ} (hz : z ∈ Ioo 0 (min ε (π / 2))) : 0 < z ∧ z < π / 2 :=
    ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hs {z : ℝ} (hz : z ∈ Ioo 0 (min ε (π / 2))) : 0 ≤ Real.sin z :=
    (Real.sin_pos_of_pos_of_lt_pi (hmem hz).1 (by linarith [(hmem hz).2, Real.pi_pos])).le
  refine eq_zero_of_infinite_isRoot E (infinite_of_injOn_mapsTo
    (f := fun z ↦ Real.sin z ^ 2) (s := Ioo 0 (min ε (π / 2))) (fun x hx y hy hxy ↦ ?_)
    (fun z hz ↦ hsub ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩)
    (Ioo_infinite (lt_min hε Real.pi_div_two_pos)))
  exact Real.injOn_sin ⟨by linarith [(hmem hx).1, Real.pi_pos], (hmem hx).2.le⟩
    ⟨by linarith [(hmem hy).1, Real.pi_pos], (hmem hy).2.le⟩
    ((sq_eq_sq₀ (hs hx) (hs hy)).1 hxy)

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
    refine (sub_eq_zero.1 (eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero (k := k)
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

/-- For `k² ≥ 1`, where `sn`, `cn` are the junk values `sin`, `cos`, there is no Lamé polynomial
of positive order without the factor `dn`. -/
private theorem not_isLamePolynomial_false_of_one_le_sq {k : ℝ} (hk : 1 ≤ k ^ 2) {n : ℕ}
    (hn : n ≠ 0) {h : ℝ} {s c : Bool} {P : ℝ[X]} : ¬IsLamePolynomial n k h s c false P := by
  intro hP
  have hsn : jacobiSn k = jacobiSn 0 := by
    ext z; simp [Real.jacobiSn_def, Real.jacobiAm_of_one_le_sq hk]
  have hcn : jacobiCn k = jacobiCn 0 := by
    ext z; simp [Real.jacobiCn_def, Real.jacobiAm_of_one_le_sq hk]
  have hF : lameTypeFactor k s c false = lameTypeFactor 0 s c false := by
    ext z; simp [lameTypeFactor_def, hsn, hcn]
  set E := h • P - lamePolynomialOperator 0 0 s c false P - C (n * (n + 1) * k ^ 2) * (X * P)
  have hE : E = 0 := by
    refine eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero (k := 0)
      (s := s) (c := c) (d := false) fun z ↦ ?_
    have h1 :=
      lame_jacobi_form_eq_lameTypeFactor_mul_eval (k := 0) (by norm_num) 0 h s c false P z
    have h2 := ((isHillSolution_ofReal_iff h _).1 hP.isHillSolution).2 z
    simp only [lamePotential_def, hF, hsn] at h1 h2
    simp only [E, eval_sub, eval_smul, eval_mul, eval_C, eval_X, smul_eq_mul] at h1 ⊢
    linear_combination h2 - h1
  have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (P.natDegree + 1)) hE
  simp only [E, coeff_sub, smul_eq_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero,
    coeff_succ_lamePolynomialOperator, coeff_natDegree,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree + 2)] at hc
  have : (n : ℝ) * (n + 1) * k ^ 2 * P.leadingCoeff = 0 := by linear_combination -hc
  simp only [mul_eq_zero, leadingCoeff_eq_zero] at this
  rcases this with ((h0 | h0) | h0) | h0
  · exact hn (by exact_mod_cast h0)
  · linarith [n.cast_nonneg (α := ℝ)]
  · nlinarith
  · exact hP.ne_zero h0

/-- For `k² ≥ 1`, where `sn`, `cn` are the junk values `sin`, `cos`, there is no Lamé polynomial
with the factor `dn`. -/
private theorem not_isLamePolynomial_true_of_one_le_sq {k : ℝ} (hk : 1 ≤ k ^ 2) {n : ℕ} {h : ℝ}
    {s c : Bool} {P : ℝ[X]} : ¬IsLamePolynomial n k h s c true P := by
  intro hP
  have hsn : jacobiSn k = Real.sin := by
    ext z; simp [Real.jacobiSn_def, Real.jacobiAm_of_one_le_sq hk]
  have hcn : jacobiCn k = Real.cos := by
    ext z; simp [Real.jacobiCn_def, Real.jacobiAm_of_one_le_sq hk]
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun z ↦
    lameTypeFactor k s c true z * P.eval (jacobiSn k z ^ 2) := ⟨_, rfl⟩
  have hsol : IsHillSolution (lamePotential n k) h fun z ↦ (u z : ℂ) := by
    rw [hu]
    exact hP.isHillSolution
  -- `g` is `u` without the factor `cn`
  set g : ℝ → ℝ := fun z ↦
    (if s then Real.sin z else 1) * √(1 - k ^ 2 * Real.sin z ^ 2) * P.eval (Real.sin z ^ 2)
    with hg
  have hug (z : ℝ) : u z = (if c then Real.cos z else 1) * g z := by
    simp only [hu, hg, lameTypeFactor_def, Real.jacobiDn_def, hsn, hcn, ite_true]
    ring
  have hgc : Continuous g := by
    refine Continuous.mul (Continuous.mul ?_ (by fun_prop)) (P.continuous.comp (by fun_prop))
    split_ifs <;> fun_prop
  have hg0 : g (π / 2) = 0 := by
    simp [hg, Real.sqrt_eq_zero_of_nonpos (by linarith : 1 - k ^ 2 ≤ 0)]
  have hd := ((isHillSolution_ofReal_iff h u).1 hsol).1.differentiable
    (by norm_num) (π / 2) |>.hasDerivAt
  have hd0 : deriv u (π / 2) = 0 := by
    cases c
    · -- `u` is even about `π / 2`
      have hr : HasDerivAt (fun z ↦ u (π - z)) (-deriv u (π / 2)) (π / 2) := by
        exact HasDerivAt.comp_const_sub π (π / 2) (by rwa [sub_half])
      have he : (fun z ↦ u (π - z)) = u := by
        funext z
        simp [hug, hg, Real.sin_pi_sub]
      rw [he] at hr
      linarith [hd.unique hr]
    · -- `u = cos * g` with `cos` and `g` vanishing at `π / 2`
      refine hd.unique (hasDerivAt_iff_tendsto_slope.2 ?_)
      have h1 := (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_cos (π / 2))).mul
        (hgc.tendsto (π / 2) |>.mono_left nhdsWithin_le_nhds)
      rw [hg0, mul_zero] at h1
      refine h1.congr fun z ↦ ?_
      simp only [slope_def_field, hug, ite_true, Real.cos_pi_div_two, hg0]
      ring
  have hW := hsol.eq_zero_of_eq_zero (continuous_lamePotential n k) (x₀ := π / 2)
    (by rw [hug, hg0, mul_zero, Complex.ofReal_zero])
    (by rw [hd.ofReal_comp.deriv, hd0, Complex.ofReal_zero])
  refine hP.ne_zero (eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero (k := k)
    (s := s) (c := c) (d := true) fun z ↦ ?_)
  have hz : u z = 0 := Complex.ofReal_eq_zero.1 (congrFun hW z)
  rwa [hu] at hz

/-- For `k² ≥ 1`, where `sn`, `cn` are the junk values `sin`, `cos`, there is no Lamé polynomial
of positive order. -/
theorem not_isLamePolynomial_of_one_le_sq {k : ℝ} (hk : 1 ≤ k ^ 2) {n : ℕ} (hn : n ≠ 0) {h : ℝ}
    {s c d : Bool} {P : ℝ[X]} : ¬IsLamePolynomial n k h s c d P := by
  cases d
  · exact not_isLamePolynomial_false_of_one_le_sq hk hn
  · exact not_isLamePolynomial_true_of_one_le_sq hk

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

/-- The polynomial part of a Lamé polynomial of order `n` and type `(s, c, d)` with eigenvalue `h`
is an eigenvector of `lamePolynomialOperator n k s c d` with eigenvalue `h`, for every real `k`. -/
theorem IsLamePolynomial.hasEigenvector {k : ℝ} {n : ℕ} {h : ℝ} {s c d : Bool} {P : ℝ[X]}
    (hP : IsLamePolynomial n k h s c d P) :
    Module.End.HasEigenvector (lamePolynomialOperator n k s c d) h P := by
  obtain hk | hk := lt_or_ge (k ^ 2) 1
  · exact ((isLamePolynomial_iff hk).1 hP).2
  -- for `k² ≥ 1` the order is zero, so the Lamé polynomial is a constant and `h = 0`
  obtain rfl : n = 0 := by_contra fun hn ↦ not_isLamePolynomial_of_one_le_sq hk hn hP
  have hdeg := hP.two_mul_natDegree_add_lameTypeDegree
  rw [lameTypeDegree_def] at hdeg
  obtain ⟨rfl, rfl, rfl⟩ : s = false ∧ c = false ∧ d = false := by
    cases s <;> cases c <;> cases d <;> simp at hdeg ⊢
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 (by omega : P.natDegree = 0)
  have h1 := ((isHillSolution_ofReal_iff h _).1 hP.isHillSolution).2 0
  have ha : a ≠ 0 := by simpa using hP.ne_zero
  obtain rfl : h = 0 := by simpa [lameTypeFactor_def, lamePotential_def, ha] using h1
  exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by
    simp [lamePolynomialOperator_apply, lameTypeDegree_def]), hP.ne_zero⟩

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
passage between the operator and its matrix is
`TauCeti.eval_charpoly_jacobiMatrix_eq_zero_iff_exists_polynomial`. -/

section Count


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
  grind

/-- The coefficient of `ηⁱ⁺¹` in `lamePolynomialOperator` in the variable `η = 1 − ξ` is
`cᵢ₊₁ rᵢ + bᵢ₊₁ rᵢ₊₁ + aᵢ₊₁ rᵢ₊₂`. -/
private theorem coeff_lamePolynomialOperator_comp_one_sub_succ (R : ℝ[X]) (i : ℕ) :
    ((lamePolynomialOperator ν k s c d (R.comp (1 - X))).comp (1 - X)).coeff (i + 1) =
      lameSubdiag ν k s c d (i + 1) * R.coeff i + lameDiag ν k s c d (i + 1) * R.coeff (i + 1) +
        lameSuperdiag k c (i + 1) * R.coeff (i + 2) := by
  rw [lamePolynomialOperator_comp_one_sub]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, lameDiag,
    lameSuperdiag, lameSubdiag]
  rcases i with _ | _ | i <;> grind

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

/-- An eigenvalue `e` of the truncated Jacobi matrix is an eigenvalue of
`lamePolynomialOperator n k s c d` with a nonzero eigenvector of degree at most `m`. -/
private theorem exists_lamePolynomialOperator_eq_smul {n m : ℕ}
    (hm : 2 * m + lameTypeDegree s c d = n) {e : ℝ}
    (he : (jacobiMatrix (lameSuperdiag k c) (lameDiag n k s c d) (lameSubdiag n k s c d)
      (m + 1)).charpoly.eval e = 0) :
    ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree ≤ m ∧ lamePolynomialOperator n k s c d P = e • P := by
  -- The truncated Jacobi matrix is the matrix of the operator in the variable `1 − ξ`.
  obtain ⟨R, hR0, hdeg, hE⟩ := (eval_charpoly_jacobiMatrix_eq_zero_iff_exists_polynomial
    coeff_lamePolynomialOperator_comp_one_sub_zero coeff_lamePolynomialOperator_comp_one_sub_succ
    (lameSubdiag_eq_zero hm) e).1 he
  refine ⟨R.comp (1 - X), fun h0 ↦ hR0 (comp_one_sub_X_eq_zero_iff.1 h0),
    natDegree_comp_one_sub_X.trans_le hdeg, ?_⟩
  rw [← comp_one_sub_X_comp_one_sub_X (lamePolynomialOperator n k s c d _), hE, mul_comp,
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
  have hR₂ : (P.comp (1 - X)).natDegree < (P.comp (1 - X)).natDegree + 2 := by omega
  simp only [← hR, coeff_lamePolynomialOperator_comp_one_sub_succ, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (lt_add_one _), coeff_eq_zero_of_natDegree_lt hR₂, mul_zero,
    add_zero] at hc
  have hlc : (P.comp (1 - X)).coeff (P.comp (1 - X)).natDegree ≠ 0 := by
    rw [coeff_natDegree, leadingCoeff_ne_zero]
    exact fun h0 ↦ hP (comp_one_sub_X_eq_zero_iff.1 h0)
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

/-- **A Lamé polynomial is unique up to a factor**: for `k² < 1`, two Lamé polynomials
of the same order, type and eigenvalue have proportional polynomial parts. -/
theorem IsLamePolynomial.exists_eq_smul (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ}
    {P Q : ℝ[X]} (hP : IsLamePolynomial n k h s c d P) (hQ : IsLamePolynomial n k h s c d Q) :
    ∃ a : ℝ, Q = a • P := by
  exact exists_eq_smul_of_hasEigenvector_lamePolynomialOperator
    ((isLamePolynomial_iff hk).1 hP).2 ((isLamePolynomial_iff hk).1 hQ).2.1

end Count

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
  cases s <;> cases c <;> cases d <;>
    simp [lameTypeFactor_def, Real.jacobiSn_two_mul_legendreK_sub hk,
      Real.jacobiCn_two_mul_legendreK_sub hk, Real.jacobiDn_two_mul_legendreK_sub hk]

/-- Under `z ↦ -z` the function `sn^s cn^c dn^d P(sn²)` is multiplied by `(-1)^s`: it is even
for `s = 0` and odd for `s = 1`. -/
theorem lameTypeFactor_mul_eval_neg (k : ℝ) (s c d : Bool) (P : ℝ[X]) (z : ℝ) :
    lameTypeFactor k s c d (-z) * P.eval (jacobiSn k (-z) ^ 2) =
      (if s then -1 else 1) * (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) := by
  rw [lameTypeFactor_neg, Real.jacobiSn_neg, neg_sq, mul_assoc]

/-- For `k² < 1`, under the reflection `z ↦ 2K - z` about `K = legendreK k` the function
`sn^s cn^c dn^d P(sn²)` is multiplied by `(-1)^c`: it is even about `K` for `c = 0` and odd about
`K` for `c = 1`. -/
theorem lameTypeFactor_mul_eval_two_mul_legendreK_sub {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool)
    (P : ℝ[X]) (z : ℝ) :
    lameTypeFactor k s c d (2 * legendreK k - z) *
        P.eval (jacobiSn k (2 * legendreK k - z) ^ 2) =
      (if c then -1 else 1) * (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) := by
  rw [lameTypeFactor_two_mul_legendreK_sub hk, Real.jacobiSn_two_mul_legendreK_sub hk, mul_assoc]

/-- For `k² < 1`, under the shift `z ↦ z + 2K` by twice `K = legendreK k` the function
`sn^s cn^c dn^d P(sn²)` is multiplied by `(-1)^s (-1)^c`: it has period `2K` when `s = c` and
antiperiod `2K` otherwise. -/
theorem lameTypeFactor_mul_eval_add_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool)
    (P : ℝ[X]) (z : ℝ) :
    lameTypeFactor k s c d (z + 2 * legendreK k) *
        P.eval (jacobiSn k (z + 2 * legendreK k) ^ 2) =
      (if s then -1 else 1) * (if c then -1 else 1) *
        (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) := by
  rw [show z + 2 * legendreK k = 2 * legendreK k - -z by ring,
    lameTypeFactor_mul_eval_two_mul_legendreK_sub hk, lameTypeFactor_mul_eval_neg]
  ring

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

/-- The value of `ξ^s (1 - ξ)^c (1 - k²ξ)^d P(ξ)²` at `ξ = sn² z` is the square of
`sn^s cn^c dn^d P(sn²)` at `z`. -/
private theorem eval_typeFactorSq_mul_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (s c d : Bool) (P : ℝ[X])
    (z : ℝ) :
    (typeFactorSq k s c d * P ^ 2).eval (jacobiSn k z ^ 2) =
      (lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2)) ^ 2 := by
  rw [eval_mul, eval_pow, ← lameTypeFactor_sq hk, mul_pow]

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
    rw [hu, eval_typeFactorSq_mul_sq hk.le]
  rw [hsq] at h₁
  have h₂ := ((typeFactorSq k s c d * P ^ 2).hasDerivAt _).comp z
    (Real.hasDerivAt_jacobiSn_sq hk z)
  linear_combination (h₁.unique h₂) / 2

/-- For a nonzero polynomial `P` and every real `k`, the function `sn^s cn^c dn^d P(sn²)` is not
identically zero. -/
theorem ofReal_lameTypeFactor_mul_eval_ne_zero {k : ℝ} {s c d : Bool} {P : ℝ[X]} (hP : P ≠ 0) :
    (fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) ≠ 0 := fun h ↦
  hP (eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero (k := k) fun z ↦ by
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
  refine sub_eq_zero.1 (eq_zero_of_forall_lameTypeFactor_mul_eval_eq_zero (k := k)
    (s := false) (c := false) (d := false) fun z ↦ ?_)
  have hUz : U.eval (jacobiSn k z ^ 2) = u z ^ 2 := eval_typeFactorSq_mul_sq hk.le s c d P z
  have hVz : V.eval (jacobiSn k z ^ 2) = w z ^ 2 := eval_typeFactorSq_mul_sq hk.le s' c' d' P' z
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

/-- For `k ≠ 0` and `k² < 1`, two Lamé polynomials of the same order and eigenvalue have zero
Wronskian as solutions of Lamé's equation. -/
private theorem wronskian_ofReal_lameTypeFactor_mul_eval_eq_zero {k : ℝ} (hk₀ : k ≠ 0)
    (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ} {s c d s' c' d' : Bool} {P P' : ℝ[X]}
    (hP : IsLamePolynomial n k h s c d P) (hP' : IsLamePolynomial n k h s' c' d' P') :
    ((lameTypeFactor k s c d 0 * P.eval (jacobiSn k 0 ^ 2) : ℝ) : ℂ) *
        deriv (fun z ↦ ((lameTypeFactor k s' c' d' z * P'.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) 0 -
      deriv (fun z ↦ ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ)) 0 *
        ((lameTypeFactor k s' c' d' 0 * P'.eval (jacobiSn k 0 ^ 2) : ℝ) : ℂ) = 0 := by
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
  rw [hderiv hud, hderiv hwd]
  exact_mod_cast hW0

/-- **A Lamé eigenvalue has Lamé polynomials of one type only.** For `k ≠ 0` and `k² < 1`, if
`sn^s cn^c dn^d P(sn²)` and `sn^s' cn^c' dn^d' P'(sn²)` are Lamé polynomials of the same order
`n` with the same eigenvalue `h`, then they have the same type (Whittaker–Watson §23.47; Dassios,
Lemma 3.3). The hypothesis `k ≠ 0` is needed: at `k = 0` the Lamé polynomials `cn = cos` and
`sn = sin` of order `1` both have eigenvalue `1`. -/
theorem IsLamePolynomial.type_eq {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ}
    {s c d s' c' d' : Bool} {P P' : ℝ[X]} (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n k h s' c' d' P') : s = s' ∧ c = c' ∧ d = d' := by
  have hW := wronskian_ofReal_lameTypeFactor_mul_eval_eq_zero hk₀ hk hP hP'
  have hu0 := ofReal_lameTypeFactor_mul_eval_ne_zero (k := k) (s := s) (c := c) (d := d) hP.ne_zero
  have hw0 := ofReal_lameTypeFactor_mul_eval_ne_zero (k := k) (s := s') (c := c') (d := d')
    hP'.ne_zero
  have hneg {s c d : Bool} {P : ℝ[X]} (z : ℝ) :
      ((lameTypeFactor k s c d (-z) * P.eval (jacobiSn k (-z) ^ 2) : ℝ) : ℂ) =
        (if s then -1 else 1) *
          ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ) := by
    rw [lameTypeFactor_mul_eval_neg]
    split_ifs <;> push_cast <;> ring
  have hrefl {s c d : Bool} {P : ℝ[X]} (z : ℝ) :
      ((lameTypeFactor k s c d (2 * legendreK k - z) *
          P.eval (jacobiSn k (2 * legendreK k - z) ^ 2) : ℝ) : ℂ) =
        (if c then -1 else 1) *
          ((lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) : ℝ) : ℂ) := by
    rw [lameTypeFactor_mul_eval_two_mul_legendreK_sub hk]
    split_ifs <;> push_cast <;> ring
  have hs : (if s then -1 else 1 : ℂ) = if s' then -1 else 1 := by_contra fun hne ↦
    hP.isHillSolution.wronskian_ne_zero_of_ne (continuous_lamePotential _ _) hP'.isHillSolution
      hu0 hw0 (f := Neg.neg) hne (fun z ↦ hneg z) (fun z ↦ hneg z) hW
  have hc : (if c then -1 else 1 : ℂ) = if c' then -1 else 1 := by_contra fun hne ↦
    hP.isHillSolution.wronskian_ne_zero_of_ne (continuous_lamePotential _ _) hP'.isHillSolution
      hu0 hw0 (f := (2 * legendreK k - ·)) hne (fun z ↦ hrefl z) (fun z ↦ hrefl z) hW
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

/-! ### The `2n + 1` eigenvalues of the Lamé polynomials of order `n` -/

section Total

variable {k : ℝ}

/-- The number of eigenvalues of each type, in a form valid for every type: for `k ≠ 0` and
`k² < 1`, it is `(n + 2 − (s + c + d))/2` when `s + c + d ≡ n (mod 2)` and `0` otherwise. -/
private theorem ncard_setOf_isLamePolynomial_eq_ite (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ)
    (s c d : Bool) :
    {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}.ncard =
      if lameTypeDegree s c d % 2 = n % 2 then (n + 2 - lameTypeDegree s c d) / 2 else 0 := by
  by_cases hm : ∃ m, 2 * m + lameTypeDegree s c d = n
  · obtain ⟨m, hm⟩ := hm
    rw [ncard_setOf_isLamePolynomial hk₀ hk hm]
    split_ifs <;> omega
  · simp only [not_exists] at hm
    have hempty : {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h ⟨P, hP⟩ ↦
        hm _ hP.two_mul_natDegree_add_lameTypeDegree
    rw [hempty, Set.ncard_empty]
    split_ifs with hpar
    · -- The parity matches, so `s + c + d > n`, and `n + 2 − (s + c + d) < 2`.
      have : n < lameTypeDegree s c d := by
        by_contra hlt
        exact hm ((n - lameTypeDegree s c d) / 2) (by omega)
      omega
    · rfl

/-- **The `2n + 1` Lamé eigenvalues** (Whittaker–Watson §§23.41, 23.47; DLMF §29.12(i)): for
`k ≠ 0` and `k² < 1`, exactly `2n + 1` values `h` admit a Lamé polynomial of order `n` of some
type. No value is shared by two types (`TauCeti.IsLamePolynomial.type_eq`), and by
`TauCeti.ncard_setOf_isLamePolynomial` the types contribute `n/2 + 1` values (type `u`) and `n/2`
values (each of `sc`, `sd`, `cd`) when `n` is even, and `(n + 1)/2` values (each of `s`, `c`, `d`)
and `(n − 1)/2` values (type `scd`) when `n` is odd. -/
theorem ncard_setOf_exists_isLamePolynomial (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ) :
    {h : ℝ | ∃ s c d P, IsLamePolynomial n k h s c d P}.ncard = 2 * n + 1 := by
  have hU : {h : ℝ | ∃ s c d P, IsLamePolynomial n k h s c d P} =
      ⋃ t : Bool × Bool × Bool, {h : ℝ | ∃ P, IsLamePolynomial n k h t.1 t.2.1 t.2.2 P} := by
    ext h
    simp [Prod.exists]
  rw [hU, Set.ncard_iUnion_of_finite (fun t ↦ finite_setOf_isLamePolynomial hk n _ _ _)
      (fun t t' htt' ↦ disjoint_setOf_isLamePolynomial hk₀ hk n htt'),
    finsum_eq_sum_of_fintype]
  simp only [ncard_setOf_isLamePolynomial_eq_ite hk₀ hk, Fintype.sum_prod_type, Fintype.sum_bool,
    lameTypeDegree_def, Bool.toNat_true, Bool.toNat_false]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn] <;> omega

/-- **The `2n + 1` Lamé eigenvalues, enumerated**: for `k ≠ 0` and `k² < 1`, the values `h` for
which Lamé's equation with `ν = n` has a Lamé polynomial of some type are exactly `2n + 1`
distinct reals `e₀ < ⋯ < e_{2n}`. -/
theorem exists_strictMono_range_eq_setOf_exists_isLamePolynomial (hk₀ : k ≠ 0) (hk : k ^ 2 < 1)
    (n : ℕ) :
    ∃ e : Fin (2 * n + 1) → ℝ, StrictMono e ∧
      Set.range e = {h : ℝ | ∃ s c d P, IsLamePolynomial n k h s c d P} := by
  have hfin : {h : ℝ | ∃ s c d P, IsLamePolynomial n k h s c d P}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [ncard_setOf_exists_isLamePolynomial hk₀ hk]; omega)
  have hcard : hfin.toFinset.card = 2 * n + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, ncard_setOf_exists_isLamePolynomial hk₀ hk]
  refine ⟨hfin.toFinset.orderEmbOfFin hcard, (hfin.toFinset.orderEmbOfFin hcard).strictMono, ?_⟩
  rw [Finset.range_orderEmbOfFin, Set.Finite.coe_toFinset]

end Total

end TauCeti
