/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Polynomial.Integral
import TauCeti.NumericalAnalysis.Quadrature.Interpolatory

/-!
# Butcher's simplifying assumptions

Butcher's simplifying assumptions are polynomial conditions on a Butcher tableau `(A, b, c)`
that reduce the number of order conditions to check by hand. An `s`-stage collocation method
with distinct nodes satisfies `B(s)` and `C(s)`. We index the monomials from zero.

* `B(p)`: `∑ i, b i * c i ^ q = 1 / (q + 1)` for `q < p`, so the quadrature rule with nodes `c`
  and weights `b` integrates `τ ^ q` over `[0, 1]` exactly;
* `C(η)`: `∑ j, A i j * c j ^ q = c i ^ (q + 1) / (q + 1)` for every stage `i` and `q < η`, so
  the quadrature rule with nodes `c` and weights `A i` integrates `τ ^ q` over `[0, c i]`
  exactly;
* `D(ζ)`: `∑ i, b i * c i ^ q * A i j = b j * (1 - c j ^ (q + 1)) / (q + 1)` for every
  column `j` and `q < ζ`. The right-hand side is `b j * ∫ x in c j..1, x ^ q`.

`B(1)` is the consistency condition `∑ i, b i = 1`, and `C(1)` is the row-sum condition
`c i = ∑ j, A i j`. With distinct nodes, `B(s)` determines the weights and `C(s)` determines the
matrix of an `s`-stage tableau, by the invertibility of the Vandermonde matrix of the nodes.

## Main declarations

* `TauCeti.ButcherTableau.SimplifyingB`: the condition `B(p)`.
* `TauCeti.ButcherTableau.SimplifyingC`: the condition `C(η)`.
* `TauCeti.ButcherTableau.SimplifyingD`: the condition `D(ζ)`.

## Main results

* `TauCeti.ButcherTableau.simplifyingB_one_iff`: `B(1)` holds iff `∑ i, b i = 1`.
* `TauCeti.ButcherTableau.simplifyingC_one_iff`: `C(1)` holds iff `c i = ∑ j, A i j` for all
  `i`.
* `TauCeti.ButcherTableau.b_eq_of_simplifyingB`: two `s`-stage tableaux with the same distinct
  nodes which both satisfy `B(s)` have the same weights.
* `TauCeti.ButcherTableau.A_eq_of_simplifyingC`: two `s`-stage tableaux with the same distinct
  nodes which both satisfy `C(s)` have the same matrix.
* `TauCeti.ButcherTableau.SimplifyingB.sum_b_mul_eval`: under `B(m)` the quadrature rule of a
  tableau integrates the polynomials of degree `< m` exactly over `[0, 1]`.
* `TauCeti.ButcherTableau.SimplifyingB.of_orthogonal`: if the nodes are the roots of a polynomial
  of degree `s` orthogonal on `[0, 1]` to the polynomials of degree `< k`, then `B(s)` gives
  `B(s + k)`.
* `TauCeti.ButcherTableau.SimplifyingB.injective_c` and
  `TauCeti.ButcherTableau.SimplifyingB.b_pos`: under `B(2s - 1)` the nodes are distinct and the
  weights are positive.
* `TauCeti.ButcherTableau.simplifyingD_of_simplifyingB_of_simplifyingC`: `B(2s)` and `C(s)` give
  `D(s)`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.7, (7.11).
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Subsection 321.
-/

public section

open Function

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- Butcher's simplifying assumption **`B(p)`**: `∑ i, b i * c i ^ q = 1 / (q + 1)` for every
`q < p`. The quadrature rule with nodes `c` and weights `b` is exact on polynomials of degree
`< p` over `[0, 1]`. -/
def SimplifyingB (p : ℕ) : Prop := ∀ q < p, ∑ i, T.b i * T.c i ^ q = 1 / (q + 1)

/-- Butcher's simplifying assumption **`C(η)`**: `∑ j, A i j * c j ^ q = c i ^ (q + 1) / (q + 1)`
for every stage `i` and every `q < η`. For each `i`, the quadrature rule with nodes `c` and
weights `A i` is exact on polynomials of degree `< η` over `[0, c i]`. -/
def SimplifyingC (η : ℕ) : Prop :=
  ∀ q < η, ∀ i, ∑ j, T.A i j * T.c j ^ q = T.c i ^ (q + 1) / (q + 1)

/-- Butcher's simplifying assumption **`D(ζ)`** requires
`∑ i, b i * c i ^ q * A i j = b j * (1 - c j ^ (q + 1)) / (q + 1)` for every column `j` and
every `q < ζ`. The weighted column sum thus equals `b j * ∫ x in c j..1, x ^ q`. -/
def SimplifyingD (ζ : ℕ) : Prop :=
  ∀ q < ζ, ∀ j, ∑ i, T.b i * T.c i ^ q * T.A i j = T.b j * (1 - T.c j ^ (q + 1)) / (q + 1)

variable {T}

theorem simplifyingB_iff {p : ℕ} :
    T.SimplifyingB p ↔ ∀ q < p, ∑ i, T.b i * T.c i ^ q = 1 / (q + 1) :=
  Iff.rfl

theorem simplifyingC_iff {η : ℕ} :
    T.SimplifyingC η ↔ ∀ q < η, ∀ i, ∑ j, T.A i j * T.c j ^ q = T.c i ^ (q + 1) / (q + 1) :=
  Iff.rfl

theorem simplifyingD_iff {ζ : ℕ} :
    T.SimplifyingD ζ ↔
      ∀ q < ζ, ∀ j, ∑ i, T.b i * T.c i ^ q * T.A i j = T.b j * (1 - T.c j ^ (q + 1)) / (q + 1) :=
  Iff.rfl

theorem SimplifyingB.mono {p p' : ℕ} (hB : T.SimplifyingB p) (hp : p' ≤ p) :
    T.SimplifyingB p' :=
  fun q hq ↦ hB q (hq.trans_le hp)

theorem SimplifyingC.mono {η η' : ℕ} (hC : T.SimplifyingC η) (hη : η' ≤ η) :
    T.SimplifyingC η' :=
  fun q hq ↦ hC q (hq.trans_le hη)

theorem SimplifyingD.mono {ζ ζ' : ℕ} (hD : T.SimplifyingD ζ) (hζ : ζ' ≤ ζ) :
    T.SimplifyingD ζ' :=
  fun q hq ↦ hD q (hq.trans_le hζ)

variable (T) in
@[simp]
theorem simplifyingB_zero : T.SimplifyingB 0 := fun _ hq ↦ absurd hq (Nat.not_lt_zero _)

variable (T) in
@[simp]
theorem simplifyingC_zero : T.SimplifyingC 0 := fun _ hq ↦ absurd hq (Nat.not_lt_zero _)

variable (T) in
@[simp]
theorem simplifyingD_zero : T.SimplifyingD 0 := fun _ hq ↦ absurd hq (Nat.not_lt_zero _)

/-- `B(1)` is the consistency condition `∑ i, b i = 1`. -/
theorem simplifyingB_one_iff : T.SimplifyingB 1 ↔ ∑ i, T.b i = 1 := by
  simp [simplifyingB_iff]

/-- `C(1)` is the row-sum condition `c i = ∑ j, A i j`. -/
theorem simplifyingC_one_iff : T.SimplifyingC 1 ↔ ∀ i, T.c i = ∑ j, T.A i j := by
  simp [simplifyingC_iff, eq_comm]

/-- `D(1)` is the column condition `∑ i, b i * A i j = b j * (1 - c j)` for every `j`. -/
theorem simplifyingD_one_iff :
    T.SimplifyingD 1 ↔ ∀ j, ∑ i, T.b i * T.A i j = T.b j * (1 - T.c j) := by
  simp [simplifyingD_iff]

/-- With distinct nodes, `B(s)` determines the weights of an `s`-stage tableau: two tableaux with
the same injective nodes which both satisfy `B(s)` have the same weights. -/
theorem b_eq_of_simplifyingB {T' : ButcherTableau s} (hc : Injective T.c) (hcc : T.c = T'.c)
    (hB : T.SimplifyingB s) (hB' : T'.SimplifyingB s) : T.b = T'.b := by
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hc fun q ↦ ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hB q q.isLt, hcc, hB' q q.isLt, sub_self]

/-- With distinct nodes, `C(s)` determines the matrix of an `s`-stage tableau: two tableaux with
the same injective nodes which both satisfy `C(s)` have the same matrix. -/
theorem A_eq_of_simplifyingC {T' : ButcherTableau s} (hc : Injective T.c) (hcc : T.c = T'.c)
    (hC : T.SimplifyingC s) (hC' : T'.SimplifyingC s) : T.A = T'.A := by
  funext i
  rw [← sub_eq_zero]
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hc fun q ↦ ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hC q q.isLt i, hcc, hC' q q.isLt i, sub_self]

section Quadrature

open Finset Polynomial MeasureTheory

/-- Under `B(m)` the quadrature rule of a tableau integrates `t ^ q`, `q < m`, exactly. -/
private theorem SimplifyingB.sum_b_mul_pow {m : ℕ} (hB : T.SimplifyingB m) (q : ℕ) (hq : q < m) :
    ∑ i, T.b i * T.c i ^ q = ∫ t in (0 : ℝ)..1, t ^ q := by
  simpa [integral_pow] using simplifyingB_iff.1 hB q hq

/-- Under the simplifying assumption `B(m)`, the quadrature rule of the weights `b` and the nodes
`c` integrates the polynomials of degree `< m` exactly over `[0, 1]`. -/
theorem SimplifyingB.sum_b_mul_eval {m : ℕ} (hB : T.SimplifyingB m) {p : ℝ[X]}
    (hp : p.degree < m) : ∑ i, T.b i * p.eval (T.c i) = ∫ t in (0 : ℝ)..1, p.eval t :=
  sum_mul_eval_eq_integral_eval hB.sum_b_mul_pow hp

/-- **Orthogonality raises the order of the quadrature.** If a tableau satisfies `B(s)` and its
nodes are roots of a polynomial `P` of degree `s` which is orthogonal on `[0, 1]` to the
polynomials of degree `< k`, then it satisfies `B(s + k)`. -/
theorem SimplifyingB.of_orthogonal (hB : T.SimplifyingB s) {P : ℝ[X]} (hP : P.degree = s)
    {k : ℕ} (horth : ∀ q : ℝ[X], q.degree < k → ∫ t in (0 : ℝ)..1, q.eval t * P.eval t = 0)
    (hroot : ∀ i, P.IsRoot (T.c i)) : T.SimplifyingB (s + k) := by
  refine simplifyingB_iff.2 fun m hm ↦ ?_
  have h := sum_mul_eval_eq_integral_eval_of_orthogonal (S := univ) (p := X ^ m) (k := k)
    (fun j _ ↦ (continuous_pow j).integrableOn_Ioc) hP
    (fun i _ ↦ hroot i) (by simpa only [intervalIntegral.integral_of_le zero_le_one] using horth)
    (w := T.b) (by simpa only [intervalIntegral.integral_of_le zero_le_one] using hB.sum_b_mul_pow)
    (by rw [degree_X_pow]; exact_mod_cast hm)
  rw [← intervalIntegral.integral_of_le zero_le_one] at h
  simpa [integral_pow] using h

/-- The nodes of a tableau satisfying `B(2s - 1)` are distinct. -/
theorem SimplifyingB.injective_c (hB : T.SimplifyingB (2 * s - 1)) : Injective T.c := by
  rw [← Set.injOn_univ, ← coe_univ]
  exact injOn_of_sum_mul_pow_eq_integral_pow (w := T.b)
    (fun j _ ↦ (continuous_pow j).integrableOn_Ioc)
    (fun _ hp _ ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact integral_eval_mul_self_pos hp zero_lt_one)
    (by simpa [intervalIntegral.integral_of_le zero_le_one] using hB.sum_b_mul_pow)

/-- Under `B(2s - 1)`, every quadrature weight is positive. -/
theorem SimplifyingB.b_pos (hB : T.SimplifyingB (2 * s - 1)) (i : Fin s) : 0 < T.b i :=
  pos_of_sum_mul_pow_eq_integral_pow (v := T.c)
    (fun j _ ↦ (continuous_pow j).integrableOn_Ioc)
    (fun _ hp _ ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact integral_eval_mul_self_pos hp zero_lt_one)
    (by simpa [intervalIntegral.integral_of_le zero_le_one] using hB.sum_b_mul_pow) (mem_univ i)

end Quadrature

/-- **`B(2s)` and `C(s)` give `D(s)`.** Both sides of `D(s)` have the same moments
`∑ j, · * c j ^ l` for `l < s`, and the nodes are distinct by `B(2s)`. -/
theorem simplifyingD_of_simplifyingB_of_simplifyingC (hB : T.SimplifyingB (2 * s))
    (hC : T.SimplifyingC s) : T.SimplifyingD s := by
  refine simplifyingD_iff.2 fun q hq ↦ ?_
  suffices h : (fun j ↦ ∑ i, T.b i * T.c i ^ q * T.A i j -
      T.b j * (1 - T.c j ^ (q + 1)) / (q + 1)) = 0 from
    fun j ↦ sub_eq_zero.1 (congrFun h j)
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (hB.mono (Nat.sub_le _ 1)).injective_c fun l ↦ ?_
  have hA : ∑ j, (∑ i, T.b i * T.c i ^ q * T.A i j) * T.c j ^ (l : ℕ) =
      (∑ i, T.b i * T.c i ^ (q + l + 1)) / (l + 1) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [simplifyingC_iff.1 hC l l.isLt i]
    ring
  have hb : ∑ j, T.b j * (1 - T.c j ^ (q + 1)) / (q + 1) * T.c j ^ (l : ℕ) =
      (∑ j, T.b j * T.c j ^ (l : ℕ) - ∑ j, T.b j * T.c j ^ (q + l + 1)) / (q + 1) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hA, hb, hB _ (by omega), hB _ (by omega)]
  push_cast
  field_simp
  ring

end ButcherTableau

end TauCeti
