/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Integrals of real polynomials

The integral of a real polynomial `p` over an interval `[a, b]` is computed termwise from its
coefficients: `∫ x in a..b, p.eval x = ∑ᵢ pᵢ (b ^ (i + 1) - a ^ (i + 1)) / (i + 1)`.

It is also computed from the values of `p` at nodes `v i`, `i ∈ s`, distinct on `s`, when
`deg p < #s`: since `p` is its own Lagrange interpolant, its integral is
`∑ i ∈ s, p (v i) ∫ x in a..b, ℓᵢ x`, with `ℓᵢ` the Lagrange basis polynomials. This is the
exactness of interpolatory quadrature rules on polynomials of degree `< #s`.

## Main results

* `Polynomial.integral_eval_eq_sum`: the integral of `p.eval` in terms of the coefficients of `p`.
* `Polynomial.intervalIntegralMulEval`: the linear pairing of a polynomial with an
  interval-integrable function.
* `Polynomial.integral_mul_eval_eq_zero_of_moments`: vanishing monomial moments imply
  vanishing pairings with degree-bounded polynomials.
* `Polynomial.sum_mul_eval_eq_integral_eval`: a quadrature rule for a locally finite measure that
  is exact on the monomials of degree `< n` is exact on every polynomial of degree `< n`.
* `Polynomial.sum_mul_eval_eq_integral_eval_of_orthogonal`: if moreover the nodes are roots of a
  polynomial of degree `n` that is orthogonal to the polynomials of degree `< k`, the rule is exact
  on every polynomial of degree `< n + k`.
* `Polynomial.injOn_of_sum_mul_pow_eq_integral_pow`,
  `Polynomial.pos_of_sum_mul_pow_eq_integral_pow`: a rule with `m` nodes exact in degree
  `< 2m - 1` has distinct nodes and positive weights if every nonzero polynomial of degree
  `< m` has positive square integral.
* `Polynomial.integral_eval_mul_eval_derivative`: the integral of a polynomial times its derivative.
* `Polynomial.integral_eval_pos`: a nonzero polynomial that is nonnegative on `[a, b]`, `a < b`,
  has positive integral over `[a, b]`.
* `Lagrange.integral_eval_eq_sum_mul_integral_basis`: the integral of `p.eval` in terms of the
  values of `p` at the nodes and the integrals of the Lagrange basis polynomials.
* `Lagrange.sum_eval_derivative_mul_integral_basis`: if `deg p' < #s`, the rule applied to `p'`
  gives `p b - p a`.
* `Lagrange.sum_pow_card_mul_integral_basis`: the rule applied to `x ^ #s` gives
  `∫ x in a..b, x ^ #s - ∫ x in a..b, ω x`, where `ω = Lagrange.nodal s v` is the node polynomial.

The identity `Polynomial.integral_eval_mul_eval_derivative` is adapted from
`integral_eval_mul_derivative` in `NASC/TimeDependentGalerkin/DiscontinuousTime.lean` of
`https://github.com/bjbraams/lean-NASC`.
-/

public section

open Finset

namespace Polynomial

/-- The integral of a real polynomial over `[a, b]`, in terms of its coefficients. -/
theorem integral_eval_eq_sum (p : ℝ[X]) (a b : ℝ) :
    ∫ x in a..b, p.eval x =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i * ((b ^ (i + 1) - a ^ (i + 1)) / (i + 1)) := by
  simp_rw [eval_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    ((continuous_pow i).const_mul _).intervalIntegrable _ _]
  exact sum_congr rfl fun i _ ↦ by rw [intervalIntegral.integral_const_mul, integral_pow]

open MeasureTheory in
/-- Pairing a real polynomial with an interval-integrable function on `[a,b]` by integration. -/
noncomputable def intervalIntegralMulEval {a b : ℝ} {μ : Measure ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u μ a b) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in a..b, u t * p.eval t ∂μ
  map_add' p q := by
    simp only [eval_add, mul_add]
    exact intervalIntegral.integral_add (hu.mul_continuousOn p.continuous.continuousOn)
      (hu.mul_continuousOn q.continuous.continuousOn)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (u _), intervalIntegral.integral_const_mul]

open MeasureTheory in
/-- The value of the polynomial pairing with an interval-integrable function. -/
@[simp]
theorem intervalIntegralMulEval_apply {a b : ℝ} {μ : Measure ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u μ a b) (p : ℝ[X]) :
    intervalIntegralMulEval hu p = ∫ t in a..b, u t * p.eval t ∂μ := (rfl)

open MeasureTheory in
/-- Vanishing monomial moments of an interval-integrable function imply orthogonality to
all polynomials of degree less than the number of moments. -/
theorem integral_mul_eval_eq_zero_of_moments {m : ℕ} {a b : ℝ} {μ : Measure ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u μ a b)
    (h : ∀ i < m, ∫ t in a..b, u t * t ^ i ∂μ = 0)
    {p : ℝ[X]} (hp : p ∈ degreeLT ℝ m) :
    ∫ t in a..b, u t * p.eval t ∂μ = 0 := by
  have hzero := (LinearMap.forall_mem_degreeLT_map_eq_zero_iff
    (intervalIntegralMulEval hu)).2 (fun i hi ↦ by simpa using h i hi)
  simpa using hzero p hp

open MeasureTheory in
/-- A quadrature rule with nodes `v i` and weights `w i`, `i ∈ s`, that integrates the monomials
`x ^ q`, `q < n`, exactly over `[a, b]` for a locally finite measure `μ` integrates every real
polynomial of degree less than `n` exactly. The nodes may coincide. -/
theorem sum_mul_eval_eq_integral_eval {ι : Type*} {s : Finset ι} {w v : ι → ℝ} {a b : ℝ} {n : ℕ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (h : ∀ q < n, ∑ i ∈ s, w i * v i ^ q = ∫ x in a..b, x ^ q ∂μ) {p : ℝ[X]}
    (hp : p.degree < n) : ∑ i ∈ s, w i * p.eval (v i) = ∫ x in a..b, p.eval x ∂μ := by
  have hzero := (LinearMap.forall_mem_degreeLT_map_eq_zero_iff
    ((∑ i ∈ s, w i • leval (v i)) - intervalIntegralMulEval
      (intervalIntegrable_const (μ := μ) (a := a) (b := b) (c := (1 : ℝ))))).2
    (fun q hq ↦ by simp [h q hq]) p (mem_degreeLT.2 hp)
  simpa [sub_eq_zero] using hzero

open MeasureTheory in
/-- **Orthogonality raises the order of a quadrature rule.** Suppose that the rule with nodes `v i`
and weights `w i`, `i ∈ S`, integrates the monomials `x ^ q`, `q < n`, exactly over `[a, b]` for a
locally finite measure `μ`, and that its nodes are roots of a polynomial `P` of degree `n` which is
orthogonal to the polynomials of degree `< k`. Then it integrates every polynomial of degree
`< n + k` exactly. -/
theorem sum_mul_eval_eq_integral_eval_of_orthogonal {ι : Type*} {S : Finset ι} {w v : ι → ℝ}
    {a b : ℝ} {n k : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {P : ℝ[X]} (hP : P.degree = n)
    (hroot : ∀ i ∈ S, P.IsRoot (v i))
    (horth : ∀ q : ℝ[X], q.degree < k → ∫ x in a..b, q.eval x * P.eval x ∂μ = 0)
    (h : ∀ q < n, ∑ i ∈ S, w i * v i ^ q = ∫ x in a..b, x ^ q ∂μ) {p : ℝ[X]}
    (hp : p.degree < (n + k : ℕ)) : ∑ i ∈ S, w i * p.eval (v i) = ∫ x in a..b, p.eval x ∂μ := by
  -- Divide `p` by `P`: the quotient contributes zero by orthogonality and the remainder is
  -- integrated exactly.
  have hne : P ≠ 0 := degree_ne_bot.mp (by rw [hP]; exact WithBot.natCast_ne_bot n)
  set q := p / P
  set r := p % P
  have hpqr : p = P * q + r := (EuclideanDomain.div_add_mod p P).symm
  have hr : r.degree < n := by simpa only [hP] using degree_mod_lt p hne
  have hq : q.degree < k := by
    rcases eq_or_ne q 0 with h | h
    · simp [h]
    have hPq : (P * q).degree < (n + k : ℕ) := by
      rw [show P * q = p - r by rw [hpqr]; ring]
      refine (degree_sub_le _ _).trans_lt (max_lt hp (hr.trans_le ?_))
      exact_mod_cast n.le_add_right k
    rw [degree_mul, hP, degree_eq_natDegree h] at hPq
    rw [degree_eq_natDegree h]
    norm_cast at hPq ⊢
    omega
  have hsplit : ∫ x in a..b, p.eval x ∂μ =
      (∫ x in a..b, q.eval x * P.eval x ∂μ) + ∫ x in a..b, r.eval x ∂μ := by
    rw [← intervalIntegral.integral_add ((q.continuous.fun_mul P.continuous).intervalIntegrable _ _)
      (r.continuous.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hpqr, eval_add, eval_mul, mul_comm]
  rw [hsplit, horth q hq, zero_add, ← sum_mul_eval_eq_integral_eval h hr]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hpqr, eval_add, eval_mul, (hroot i hi).eq_zero, zero_mul, zero_add]

/-- `∫ₐᵇ W W' = (W(b)² - W(a)²) / 2` for a real polynomial `W`. -/
theorem integral_eval_mul_eval_derivative (W : ℝ[X]) (a b : ℝ) :
    ∫ t in a..b, W.eval t * W.derivative.eval t = (W.eval b ^ 2 - W.eval a ^ 2) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ W.eval t ^ 2 / 2)
    (fun x _ ↦ by convert ((W.hasDerivAt x).pow 2).div_const 2 using 1; ring)
    ((by fun_prop : Continuous fun t ↦ W.eval t * W.derivative.eval t).intervalIntegrable a b)]
  ring

open MeasureTheory in
/-- A nonzero real polynomial that is nonnegative on `[a, b]`, with `a < b`, has positive integral
over `[a, b]`, since it vanishes at only finitely many points. -/
theorem integral_eval_pos {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) : 0 < ∫ x in a..b, p.eval x := by
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ?_
    (p.continuous.intervalIntegrable a b)]
  · refine ⟨hab, lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc a b \ p.roots.toFinset) ?_)⟩
    · rw [measure_sdiff_null (p.roots.toFinset.finite_toSet.measure_zero _), Real.volume_Ioc]
      simpa using hab
    · exact fun x hx => ⟨by simpa [hp] using hx.2, hx.1⟩
  · rw [Set.uIoc_of_le hab.le]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => hnn x ⟨hx.1.le, hx.2⟩)

/-- The square of a nonzero real polynomial has positive integral over `[a, b]` when `a < b`. -/
theorem integral_eval_mul_self_pos {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < ∫ x in a..b, p.eval x * p.eval x := by
  simpa only [eval_mul] using integral_eval_pos (mul_ne_zero hp hp) hab
    (fun x _ ↦ by rw [eval_mul]; exact mul_self_nonneg _)

open MeasureTheory in
private theorem sum_mul_eval_mul_self_pos {ι : Type*} {S : Finset ι} {w v : ι → ℝ} {a b : ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < #S → 0 < ∫ x in a..b, p.eval x * p.eval x ∂μ)
    (h : ∀ q < 2 * #S - 1, ∑ i ∈ S, w i * v i ^ q = ∫ x in a..b, x ^ q ∂μ)
    {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree < #S) :
    0 < ∑ i ∈ S, w i * (p.eval (v i) * p.eval (v i)) := by
  have hdeg : (p * p).degree < (2 * #S - 1 : ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_mul hp hp]
    exact_mod_cast (by omega : p.natDegree + p.natDegree < 2 * #S - 1)
  have heq := sum_mul_eval_eq_integral_eval h hdeg
  simp only [eval_mul] at heq
  exact heq.symm ▸ hpos p hp hd

open MeasureTheory in
/-- A quadrature rule exact in degree `< 2 #S - 1` has distinct nodes if every nonzero
polynomial of degree `< #S` has positive square integral against `μ` on `[a, b]`. -/
theorem injOn_of_sum_mul_pow_eq_integral_pow {ι : Type*} {S : Finset ι} {w v : ι → ℝ} {a b : ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < #S → 0 < ∫ x in a..b, p.eval x * p.eval x ∂μ)
    (h : ∀ q < 2 * #S - 1, ∑ i ∈ S, w i * v i ^ q = ∫ x in a..b, x ^ q ∂μ) :
    Set.InjOn v S := by
  by_contra hinj
  set D := S.image v
  have hD : #D < #S := card_image_le.lt_of_ne fun h ↦ hinj (card_image_iff.1 h)
  -- The nodal polynomial on the distinct nodes vanishes at every quadrature node.
  have hsum := sum_mul_eval_mul_self_pos hpos h (p := Lagrange.nodal D id)
    Lagrange.nodal_ne_zero (by rw [Lagrange.natDegree_nodal]; exact hD)
  apply hsum.ne
  symm
  refine sum_eq_zero fun i hi ↦ ?_
  have hz : (Lagrange.nodal D id).eval (v i) = 0 :=
    Lagrange.eval_nodal_at_node (v := id) (mem_image_of_mem v hi)
  rw [hz, zero_mul, mul_zero]

open MeasureTheory in
/-- A quadrature rule exact in degree `< 2 #S - 1` has positive weights if every nonzero
polynomial of degree `< #S` has positive square integral against `μ` on `[a, b]`. -/
theorem pos_of_sum_mul_pow_eq_integral_pow {ι : Type*} {S : Finset ι} {w v : ι → ℝ} {a b : ℝ}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree < #S → 0 < ∫ x in a..b, p.eval x * p.eval x ∂μ)
    (h : ∀ q < 2 * #S - 1, ∑ i ∈ S, w i * v i ^ q = ∫ x in a..b, x ^ q ∂μ)
    {i : ι} (hi : i ∈ S) : 0 < w i := by
  classical
  have hinj := injOn_of_sum_mul_pow_eq_integral_pow hpos h
  have hc := card_pos.2 ⟨i, hi⟩
  have hsum := sum_mul_eval_mul_self_pos hpos h (Lagrange.basis_ne_zero hinj hi)
    (by rw [Lagrange.natDegree_basis hinj hi]; omega)
  rw [sum_eq_single_of_mem i hi fun j hj hji ↦ by
    simp [Lagrange.eval_basis_of_ne hji.symm hj],
    Lagrange.eval_basis_self hinj hi, mul_one, mul_one] at hsum
  exact hsum

end Polynomial

namespace Lagrange

open Polynomial

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}

/-- Interpolatory quadrature is exact on polynomials of degree `< #s`: for nodes `v` distinct on
`s`, the integral of such a real polynomial `p` over `[a, b]` is the sum over the nodes of
`p (v i)` times the integral of the Lagrange basis polynomial `ℓᵢ` over `[a, b]`. -/
theorem integral_eval_eq_sum_mul_integral_basis (hvs : Set.InjOn v s) {p : ℝ[X]}
    (hp : p.degree < #s) (a b : ℝ) :
    ∫ x in a..b, p.eval x = ∑ i ∈ s, p.eval (v i) * ∫ x in a..b, (Lagrange.basis s v i).eval x := by
  conv_lhs => rw [eq_interpolate hvs hp]
  simp_rw [interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    ((Polynomial.continuous _).const_mul _).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul]


/-- If the derivative of a real polynomial `p` has degree `< #s`, the interpolatory quadrature
rule of the nodes `v i`, `i ∈ s`, distinct on `s`, applied to `p'` over `[a, b]` gives
`p b - p a`. -/
theorem sum_eval_derivative_mul_integral_basis (hvs : Set.InjOn v s) {p : ℝ[X]}
    (hp : (derivative p).degree < #s) (a b : ℝ) :
    ∑ i ∈ s, (derivative p).eval (v i) * ∫ x in a..b, (Lagrange.basis s v i).eval x =
      p.eval b - p.eval a := by
  rw [← integral_eval_eq_sum_mul_integral_basis hvs hp,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Polynomial.hasDerivAt p x)
      ((Polynomial.continuous _).intervalIntegrable _ _)]

/-- The interpolatory quadrature rule of the nodes `v i`, `i ∈ s`, distinct on `s`, applied to
`x ^ #s` over `[a, b]`, gives the integral of `x ^ #s` minus the integral of the node polynomial
`Lagrange.nodal s v`. -/
theorem sum_pow_card_mul_integral_basis (hvs : Set.InjOn v s) (a b : ℝ) :
    ∑ i ∈ s, v i ^ #s * ∫ x in a..b, (Lagrange.basis s v i).eval x =
      (∫ x in a..b, x ^ #s) - ∫ x in a..b, (nodal s v).eval x := by
  -- `X ^ #s - nodal s v` is an interpolant, so it has degree `< #s`
  have hR : ((X : ℝ[X]) ^ #s - nodal s v).degree < #s := by
    rw [← interpolate_pow_card hvs]
    exact degree_interpolate_lt _ hvs
  have hexact := integral_eval_eq_sum_mul_integral_basis hvs hR a b
  simp only [eval_sub, eval_pow, eval_X] at hexact
  rw [← intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow _)
    ((Polynomial.continuous _).intervalIntegrable _ _), hexact]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [eval_nodal_at_node hi, sub_zero]

end Lagrange
