/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Data.Nat.Choose.AddPow

/-!
# Taylor's formula with integral remainder for integrable densities

For a natural number `m`, a base point `a`, coefficients `d : ℕ → ℝ` and a function `u : ℝ → ℝ`,
`TauCeti.taylorRep m a d u` is the function
$$x \mapsto \sum_{j < m} d_j \frac{(x - a)^j}{j!}
  + \int_a^x \frac{(x - s)^{m-1}}{(m-1)!} u(s)\,ds.$$
For `m ≥ 1`, when `u` is the `m`-th derivative of a function `f` of class `C^m` and
`d_j = f^{(j)}(a)`, this is Taylor's formula with integral remainder. For `m = 0` the sum is empty
and the formula is the primitive `x ↦ ∫_a^x u`, which is not `f` in general; the statements below
that need the Taylor reading assume `m ≠ 0`. For `m ≥ 1` and integrable `u` it describes the
functions whose derivative of order `m - 1` is absolutely continuous, with `m`-th derivative `u`
almost everywhere; with `u ∈ Lᵖ[a, b]` these are the Sobolev functions `W^{m,p}[a, b]`. Statements
about such functions on an interval can therefore be phrased through the data `(d, u)`, without
weak derivatives, as in the Jackson estimates of spline approximation.

This file develops the representation:

* it depends only on the coefficients `d j`, `j < m`, and on the class of `u` almost everywhere
  (on an interval with endpoint `a`, only on the class of `u` almost everywhere on that interval),
  and it is linear in the data `(d, u)`: additive at every `x` such that the densities are
  integrable between `a` and `x`, and homogeneous without hypotheses;
* it is continuous on every interval with endpoint `a` on which `u` is integrable;
* the base point can be moved: for `m ≥ 1`, if `u` is integrable between `a` and `α` and between
  `α` and `x`, then `taylorRep m a d u x = taylorRep m α e u x`, where
  `e i = taylorRep (m - i) a (d (i + ·)) u α`;
* for `r < m` its `r`-th derivative is `taylorRep (m - r) a (d (r + ·)) u` on every open
  interval `(b, c)` containing `a` in its closure on whose closure `u` is integrable, and its
  derivative of order `m - 1` has derivative `u` almost everywhere there (with global versions
  for locally integrable `u`);
* local polynomial approximation: on an interval `I = [α, β]`, the Taylor polynomial at `α`
  approximates `taylorRep m α d u` with `‖f - P‖_{Lᵖ(I)} ≤ |I|^m ‖u‖_{Lᵖ(I)} / (m - 1)!` for
  `m ≥ 1`, `1 ≤ p ≤ ∞` and `u` integrable on `I`; after a change of base point, if moreover `u`
  is integrable between `a` and `α`, then `taylorRep m a d u` is approximated on `I` by a
  polynomial of degree less than `m` with the same bound.

The estimate is the elementary one-dimensional form of the Bramble–Hilbert lemma.

## Main definitions

* `TauCeti.taylorRep`: Taylor's formula of order `m` with integral remainder.

## Main results

* `TauCeti.eqOn_taylorRep_of_ae_eq`, `TauCeti.taylorRep_congr_ae`,
  `TauCeti.taylorRep_congr_coeff`: dependence only on the relevant data, on an interval with
  endpoint `a` or globally.
* `TauCeti.taylorRep_add`, `TauCeti.taylorRep_sub`: additivity in the data at `x`, for densities
  integrable between `a` and `x`; `TauCeti.taylorRep_smul`: homogeneity in the data.
* `TauCeti.integral_pow_div_factorial_mul_eq_sum`: the remainder kernel `(x - s)^n / n!` expanded
  around another point, inside the integral.
* `TauCeti.continuousOn_taylorRep`: continuity on an interval of integrability with endpoint `a`.
* `TauCeti.taylorRep_eq_taylorRep`: change of base point.
* `TauCeti.hasDerivAt_taylorRep`, `TauCeti.eqOn_iteratedDeriv_taylorRep`,
  `TauCeti.iteratedDeriv_taylorRep`: derivatives of the representation.
* `TauCeti.ae_hasDerivAt_iteratedDeriv_taylorRep_of_integrableOn`,
  `TauCeti.ae_hasDerivAt_iteratedDeriv_taylorRep`: the derivative of order `m - 1` has derivative
  `u` almost everywhere (for `m ≥ 1`, the `m`-th derivative is `u`).
* `TauCeti.abs_taylorRep_sub_sum_le`, `TauCeti.abs_taylorRep_sub_sum_le_of_mem_Icc`: pointwise
  and uniform bounds on the integral remainder.
* `TauCeti.eLpNorm_taylorRep_sub_sum_le`: the `Lᵖ` bound on the integral remainder.
* `TauCeti.exists_polynomial_eLpNorm_taylorRep_sub_le`: local polynomial approximation of
  `taylorRep m a d u` on any interval.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer (1993), Chapter 7,
  (7.12), p. 225.
-/

public section

open Finset MeasureTheory Set Polynomial
open scoped ENNReal Interval Nat Topology

namespace TauCeti

/-- Taylor's formula of order `m` at `a` with integral remainder: the function
`x ↦ ∑_{j<m} d j (x - a)^j / j! + ∫_a^x (x - s)^(m-1) / (m-1)! u s ds`. For `m ≥ 1` and `u`
integrable on `[a, b]`, these are the functions of the Sobolev class `W^{m,1}[a, b]`, with
`m`-th derivative `u` almost everywhere; for `m = 0` the formula gives the primitive
`x ↦ ∫_a^x u`. -/
noncomputable def taylorRep (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, d j * (x - a) ^ j / j ! + ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1)! * u s

/-- The defining formula of `taylorRep`. -/
theorem taylorRep_def (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep m a d u x =
      ∑ j ∈ range m, d j * (x - a) ^ j / j ! +
        ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1)! * u s :=
  (rfl)

/-- The integral remainder of `taylorRep`: the difference between the representation and its
Taylor polynomial. -/
theorem taylorRep_sub_sum (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep m a d u x - ∑ j ∈ range m, d j * (x - a) ^ j / j ! =
      ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1)! * u s := by
  rw [taylorRep_def, add_sub_cancel_left]

/-- The representation of order `0` is the primitive of `u` vanishing at `a`. -/
@[simp]
theorem taylorRep_zero (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep 0 a d u x = ∫ s in a..x, u s := by
  simp [taylorRep_def]

/-- The representation of order `1` is `d 0` plus the primitive of `u` vanishing at `a`. -/
@[simp]
theorem taylorRep_one (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep 1 a d u x = d 0 + ∫ s in a..x, u s := by
  simp [taylorRep_def]

/-- At its base point, a representation of positive order takes the value of its first
coefficient. -/
@[simp]
theorem taylorRep_self {m : ℕ} (hm : m ≠ 0) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    taylorRep m a d u a = d 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp [taylorRep_def, Finset.sum_range_succ']

/-- On an interval `[a, b]` with endpoint the base point, `taylorRep m a d u` depends on `u` only
through its class almost everywhere on that interval. -/
theorem eqOn_taylorRep_of_ae_eq (m : ℕ) {a b : ℝ} (d : ℕ → ℝ) {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (uIcc a b)] v) :
    EqOn (taylorRep m a d u) (taylorRep m a d v) (uIcc a b) := by
  intro x hx
  simp only [taylorRep_def]
  congr 1
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIcc] at h
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h] with s hs hsx
  rw [hs (uIcc_subset_uIcc_left hx (uIoc_subset_uIcc hsx))]

/-- `taylorRep m a d u` depends on `u` only through its class almost everywhere. -/
theorem taylorRep_congr_ae (m : ℕ) (a : ℝ) (d : ℕ → ℝ) {u v : ℝ → ℝ} (h : u =ᵐ[volume] v) :
    taylorRep m a d u = taylorRep m a d v :=
  funext fun _ ↦ eqOn_taylorRep_of_ae_eq m d (ae_restrict_of_ae h) right_mem_uIcc

/-- `taylorRep m a d u` depends on `d` only through the coefficients `d j`, `j < m`. -/
theorem taylorRep_congr_coeff (m : ℕ) (a : ℝ) {d e : ℕ → ℝ} (h : ∀ j < m, d j = e j)
    (u : ℝ → ℝ) : taylorRep m a d u = taylorRep m a e u := by
  ext x
  simp only [taylorRep_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)]

/-- `taylorRep m a d u x` is additive in the data `(d, u)` when `u` and `v` are integrable
between `a` and `x`. -/
theorem taylorRep_add (m : ℕ) {a x : ℝ} (d e : ℕ → ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) (hv : IntervalIntegrable v volume a x) :
    taylorRep m a (d + e) (u + v) x = taylorRep m a d u x + taylorRep m a e v x := by
  simp only [taylorRep_def, Pi.add_apply, mul_add, add_mul, add_div, Finset.sum_add_distrib]
  rw [intervalIntegral.integral_add (hu.continuousOn_mul (by fun_prop))
    (hv.continuousOn_mul (by fun_prop))]
  ring

/-- `taylorRep m a d u x` is subtractive in the data `(d, u)` when `u` and `v` are integrable
between `a` and `x`. -/
theorem taylorRep_sub (m : ℕ) {a x : ℝ} (d e : ℕ → ℝ) {u v : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) (hv : IntervalIntegrable v volume a x) :
    taylorRep m a (d - e) (u - v) x = taylorRep m a d u x - taylorRep m a e v x := by
  simp only [taylorRep_def, Pi.sub_apply, mul_sub, sub_mul, sub_div, Finset.sum_sub_distrib]
  rw [intervalIntegral.integral_sub (hu.continuousOn_mul (by fun_prop))
    (hv.continuousOn_mul (by fun_prop))]
  ring

/-- `taylorRep m a d u` is homogeneous in the data `(d, u)`. -/
theorem taylorRep_smul (m : ℕ) (a c : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    taylorRep m a (c • d) (c • u) = c • taylorRep m a d u := by
  ext x
  simp only [taylorRep_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- **Moving the centre of the remainder kernel.** If `u` is integrable between `b` and `c`, the
integral of `u` against the Taylor remainder kernel `(x - s)^n / n!`, expanded around a point `α`,
is a polynomial in `x - α` whose coefficients are the integrals of `u` against the kernels
`(α - s)^(n-i) / (n-i)!`. This is the kernel-level identity behind the change of base point
`TauCeti.taylorRep_eq_taylorRep` and the continuity of `TauCeti.taylorRep`. -/
theorem integral_pow_div_factorial_mul_eq_sum {u : ℝ → ℝ} {b c : ℝ}
    (hu : IntervalIntegrable u volume b c) (n : ℕ) (x α : ℝ) :
    ∫ s in b..c, (x - s) ^ n / n ! * u s =
      ∑ i ∈ range (n + 1), (x - α) ^ i / i ! *
        ∫ s in b..c, (α - s) ^ (n - i) / (n - i)! * u s := by
  have hexp (s : ℝ) : (x - s) ^ n / n ! * u s =
      ∑ i ∈ range (n + 1), (x - α) ^ i / i ! * ((α - s) ^ (n - i) / (n - i)! * u s) := by
    rw [show x - s = (x - α) + (α - s) by ring, Nat.add_pow_div_factorial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (hu.continuousOn_mul (by fun_prop)).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _

/-- The representation `taylorRep m a d u` is continuous on every interval `[a, b]` on which `u`
is integrable. -/
theorem continuousOn_taylorRep (m : ℕ) {a b : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntegrableOn u (uIcc a b)) : ContinuousOn (taylorRep m a d u) (uIcc a b) := by
  have heq : EqOn (taylorRep m a d u) (fun x ↦ ∑ j ∈ range m, d j * (x - a) ^ j / j ! +
      ∑ i ∈ range (m - 1 + 1), (x - a) ^ i / i ! *
        ∫ s in a..x, (a - s) ^ (m - 1 - i) / (m - 1 - i)! * u s) (uIcc a b) := fun x hx ↦ by
    rw [taylorRep_def, integral_pow_div_factorial_mul_eq_sum
      (hu.mono_set (uIcc_subset_uIcc_left hx)).intervalIntegrable]
  refine ContinuousOn.congr ?_ heq
  refine (Continuous.continuousOn (by fun_prop)).add
    (continuousOn_finsetSum _ fun i _ ↦ (Continuous.continuousOn (by fun_prop)).mul ?_)
  exact intervalIntegral.continuousOn_primitive_interval
    (hu.continuousOn_mul (Continuous.continuousOn (by fun_prop)) isCompact_uIcc)

/-- **Change of base point.** If `u` is integrable between `a` and `α` and between `α` and `x`,
then the representation of order `m ≥ 1` at `a` agrees at `x` with the representation of the same
`u` at `α`, whose coefficients `taylorRep (m - i) a (d (i + ·)) u α`, `i < m`, are the values at
`α` of the representations of the derivatives. -/
theorem taylorRep_eq_taylorRep {m : ℕ} (hm : m ≠ 0) {a α x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (huα : IntervalIntegrable u volume a α) (hux : IntervalIntegrable u volume α x) :
    taylorRep m a d u x =
      taylorRep m α (fun i ↦ taylorRep (m - i) a (fun j ↦ d (i + j)) u α) u x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp only [taylorRep_def, Nat.succ_sub_one]
  -- Split the remainder at `α` and expand the kernel on `[a, α]` around `α`.
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (huα.continuousOn_mul (by fun_prop)) (hux.continuousOn_mul (by fun_prop)),
    integral_pow_div_factorial_mul_eq_sum huα n x α]
  -- Expand the Taylor polynomial at `a` around `α`.
  have hpoly : ∑ j ∈ range (n + 1), d j * (x - a) ^ j / j ! =
      ∑ i ∈ range (n + 1), (x - α) ^ i / i ! *
        ∑ l ∈ range (n + 1 - i), d (i + l) * (α - a) ^ l / l ! := by
    have hexp (j : ℕ) : d j * (x - a) ^ j / j ! = ∑ i ∈ range (j + 1),
        (fun i l ↦ (x - α) ^ i / i ! * (d (i + l) * (α - a) ^ l / l !)) i (j - i) := by
      rw [mul_div_assoc, show x - a = (x - α) + (α - a) by ring, Nat.add_pow_div_factorial,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp only
      rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hexp j]
    refine (Finset.sum_range_diag_flip (n + 1)
      fun i l ↦ (x - α) ^ i / i ! * (d (i + l) * (α - a) ^ l / l !)).trans ?_
    simp only [Finset.mul_sum]
  rw [hpoly]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show n + 1 - i - 1 = n - i by omega]
  ring

/-- **Pointwise bound on the integral remainder.** The representation of order `m` differs from
its Taylor polynomial at `x` by at most `|x - a|^(m-1) / (m-1)!` times the integral of `|u|`
between `a` and `x`. -/
theorem abs_taylorRep_sub_sum_le (m : ℕ) {a x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) :
    |taylorRep m a d u x - (∑ j ∈ range m, d j * (x - a) ^ j / j !)| ≤
      |x - a| ^ (m - 1) / (m - 1)! * |(∫ s in a..x, |u s|)| := by
  rw [taylorRep_sub_sum, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc,
    abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc fun s _ ↦ abs_nonneg (u s)),
    ← integral_const_mul]
  have hui : IntegrableOn u (Ι a x) := hu.def'
  refine setIntegral_mono_on ?_ (hui.norm.const_mul _) measurableSet_uIoc fun s hs ↦ ?_
  · exact ((intervalIntegrable_iff.1 (hu.continuousOn_mul
      (g := fun s ↦ (x - s) ^ (m - 1) / (m - 1)!) (by fun_prop)))).norm
  · simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
    have hxs : |x - s| ≤ |x - a| := abs_sub_right_of_mem_uIcc (uIoc_subset_uIcc hs)
    gcongr

/-- **Uniform bound on the integral remainder.** On `[a, b]`, the representation of order `m` at
`a` differs from its Taylor polynomial by at most `(b - a)^(m-1) / (m-1)!` times `∫_a^b |u|`. -/
theorem abs_taylorRep_sub_sum_le_of_mem_Icc (m : ℕ) {a b x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a b) (hx : x ∈ Icc a b) :
    |taylorRep m a d u x - (∑ j ∈ range m, d j * (x - a) ^ j / j !)| ≤
      (b - a) ^ (m - 1) / (m - 1)! * ∫ s in a..b, |u s| := by
  refine (abs_taylorRep_sub_sum_le m d
    (hu.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hx)))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.2 hx.1),
    abs_of_nonneg (intervalIntegral.integral_nonneg hx.1 fun s _ ↦ abs_nonneg (u s))]
  have hab : a ≤ b := hx.1.trans hx.2
  gcongr
  · exact intervalIntegral.integral_nonneg hx.1 fun s _ ↦ abs_nonneg (u s)
  · exact sub_nonneg.2 hx.1
  · exact hx.2
  · exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun s ↦ abs_nonneg (u s)) hu.abs

/-! ### Derivatives -/

/-- The polynomial `∑_{i < n + 2} e i (y - x)^i / i!` has derivative `e 1` at `x`. -/
private theorem hasDerivAt_sum_mul_sub_pow_div_factorial (n : ℕ) (e : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ ∑ i ∈ range (n + 2), e i * (y - x) ^ i / i !) (e 1) x := by
  have h := HasDerivAt.fun_sum (u := range (n + 2)) fun i _ ↦
    ((((hasDerivAt_id x).sub_const x).pow i).const_mul (e i)).div_const (i ! : ℝ)
  convert h using 1
  · ext y
    simp
  · simp only [id_eq, sub_self, mul_one]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp

/-- **Derivative of the representation.** If `u` is integrable between `a` and `x` and near `x`,
then `taylorRep (n + 2) a d u` is differentiable at `x`, with derivative the representation of
order `n + 1` with the shifted coefficients `d (1 + ·)`. -/
theorem hasDerivAt_taylorRep (n : ℕ) {a x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hua : IntervalIntegrable u volume a x) (hu : IntegrableAtFilter u (𝓝 x)) :
    HasDerivAt (taylorRep (n + 2) a d u) (taylorRep (n + 1) a (fun j ↦ d (1 + j)) u x) x := by
  obtain ⟨s, hs, hus⟩ := hu
  obtain ⟨b, c, hxbc, hbc, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hs
  have hubc : IntegrableOn u (Icc b c) := hus.mono_set hsub
  have hux (y : ℝ) (hy : y ∈ Icc b c) : IntervalIntegrable u volume x y :=
    (hubc.mono_set (uIcc_subset_Icc hxbc hy)).intervalIntegrable
  -- Near `x`, the representation is its Taylor polynomial at `x` plus the remainder `R`.
  set e : ℕ → ℝ := fun i ↦ taylorRep (n + 2 - i) a (fun j ↦ d (i + j)) u x
  set R : ℝ → ℝ := fun y ↦
    taylorRep (n + 2) x e u y - ∑ i ∈ range (n + 2), e i * (y - x) ^ i / (i !)
  have heq : taylorRep (n + 2) a d u =ᶠ[𝓝 x]
      fun y ↦ (∑ i ∈ range (n + 2), e i * (y - x) ^ i / (i !)) + R y := by
    filter_upwards [hbc] with y hy
    rw [taylorRep_eq_taylorRep (by omega : n + 2 ≠ 0) d hua (hux y hy)]
    exact (add_sub_cancel _ _).symm
  -- The remainder is `o(y - x)`: it is bounded by `|y - x| G(y)` with `G(y) → 0`.
  have hR : HasDerivAt R 0 x := by
    set G : ℝ → ℝ := fun y ↦ |y - x| ^ n / (n + 1)! * |(∫ s in x..y, |u s|)|
    have hF : ContinuousAt (fun y ↦ ∫ s in x..y, |u s|) x := by
      have hbc' : b ≤ c := hxbc.1.trans hxbc.2
      refine (intervalIntegral.continuousOn_primitive_interval' (b₁ := b) (b₂ := c)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc').2 hubc).abs ?_).continuousAt ?_
      · rwa [uIcc_of_le hbc']
      · rwa [uIcc_of_le hbc']
    have hG : Filter.Tendsto G (𝓝 x) (𝓝 0) := by
      have : ContinuousAt G x := by fun_prop
      simpa [G] using this.tendsto
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hbc, hG.eventually (ge_mem_nhds hε)] with y hy hGy
    have hb := abs_taylorRep_sub_sum_le (n + 2) e (hux y hy)
    rw [show n + 2 - 1 = n + 1 by omega, pow_succ'] at hb
    have hRx : R x = 0 := by simp [R, taylorRep_sub_sum]
    simp only [hRx, sub_zero, smul_zero, Real.norm_eq_abs]
    calc |R y| ≤ |y - x| * G y := by rw [mul_div_assoc, mul_assoc] at hb; exact hb
      _ ≤ |y - x| * ε := by gcongr
      _ = ε * |y - x| := mul_comm _ _
  have he1 : e 1 = taylorRep (n + 1) a (fun j ↦ d (1 + j)) u x := by
    simp only [e, show n + 2 - 1 = n + 1 by omega]
  have h := (hasDerivAt_sum_mul_sub_pow_div_factorial n e x).add hR
  rw [add_zero, he1] at h
  exact h.congr_of_eventuallyEq heq

/-- If `u` is integrable between `a` and `x` and near `x`, the derivative of
`taylorRep (n + 2) a d u` at `x` is the representation of order `n + 1` with the shifted
coefficients `d (1 + ·)`. -/
theorem deriv_taylorRep (n : ℕ) {a x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hua : IntervalIntegrable u volume a x) (hu : IntegrableAtFilter u (𝓝 x)) :
    deriv (taylorRep (n + 2) a d u) x = taylorRep (n + 1) a (fun j ↦ d (1 + j)) u x :=
  (hasDerivAt_taylorRep n d hua hu).deriv

/-- **Iterated derivatives on an interval.** If `u` is integrable on `[b, c]` and `a ∈ [b, c]`,
then for `r < m` the `r`-th derivative of `taylorRep m a d u` agrees on `(b, c)` with the
representation of order `m - r` with the shifted coefficients `d (r + ·)`. -/
theorem eqOn_iteratedDeriv_taylorRep {r m : ℕ} (hrm : r < m) {a b c : ℝ} (d : ℕ → ℝ)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Icc b c)) (ha : a ∈ Icc b c) :
    EqOn (iteratedDeriv r (taylorRep m a d u)) (taylorRep (m - r) a (fun j ↦ d (r + j)) u)
      (Ioo b c) := by
  induction r with
  | zero => intro x _; simp
  | succ r ih =>
    intro x hx
    obtain ⟨n, hn⟩ : ∃ n, m - r = n + 2 := ⟨m - r - 2, by omega⟩
    have hev : iteratedDeriv r (taylorRep m a d u) =ᶠ[𝓝 x]
        taylorRep (n + 2) a (fun j ↦ d (r + j)) u := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [ih (by omega) hy, hn]
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_taylorRep n _
      (hu.mono_set (uIcc_subset_Icc ha (Ioo_subset_Icc_self hx))).intervalIntegrable
      ⟨Icc b c, Icc_mem_nhds hx.1 hx.2, hu⟩, show m - (r + 1) = n + 1 by omega]
    simp only [add_assoc, add_comm 1]

/-- For locally integrable `u` and `r < m`, the `r`-th derivative of `taylorRep m a d u` is the
representation of order `m - r` with the shifted coefficients `d (r + ·)`. -/
theorem iteratedDeriv_taylorRep {r m : ℕ} (hrm : r < m) (a : ℝ) (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : LocallyIntegrable u volume) :
    iteratedDeriv r (taylorRep m a d u) = taylorRep (m - r) a (fun j ↦ d (r + j)) u := by
  ext x
  refine eqOn_iteratedDeriv_taylorRep hrm d (b := min a x - 1) (c := max a x + 1)
    (hu.integrableOn_isCompact isCompact_Icc) ?_ ?_
  · constructor <;> linarith [min_le_left a x, le_max_left a x]
  · constructor <;> linarith [min_le_right a x, le_max_right a x]

/-- **The derivative of order `m - 1` of the representation has derivative `u` on an
interval.** If `u` is integrable on `[b, c]` and `a ∈ [b, c]`, then at almost every `x ∈ (b, c)`
the derivative of order `m - 1` of `taylorRep m a d u` has derivative `u x` (for `m ≥ 1`, the
`m`-th derivative is `u`). -/
theorem ae_hasDerivAt_iteratedDeriv_taylorRep_of_integrableOn {m : ℕ} {a b c : ℝ} (d : ℕ → ℝ)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Icc b c)) (ha : a ∈ Icc b c) :
    ∀ᵐ x, x ∈ Ioo b c → HasDerivAt (iteratedDeriv (m - 1) (taylorRep m a d u)) (u x) x := by
  have hbc : b ≤ c := ha.1.trans ha.2
  have hu' : IntervalIntegrable u volume b c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).2 hu
  -- On `(b, c)`, the derivative of order `m - 1` is a constant plus the primitive of `u`.
  obtain ⟨e, hev⟩ : ∃ e : ℝ, EqOn (iteratedDeriv (m - 1) (taylorRep m a d u))
      (fun y ↦ e + ∫ s in a..y, u s) (Ioo b c) := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact ⟨0, fun y _ ↦ by simp⟩
    · refine ⟨d (m - 1 + 0), fun y hy ↦ ?_⟩
      rw [eqOn_iteratedDeriv_taylorRep (by omega) d hu ha hy, show m - (m - 1) = 1 by omega,
        taylorRep_one]
  filter_upwards [hu'.ae_hasDerivAt_integral] with x hx hxbc
  rw [uIcc_of_le hbc] at hx
  exact ((hx (Ioo_subset_Icc_self hxbc) a ha).const_add e).congr_of_eventuallyEq
    (hev.eventuallyEq_of_mem (Ioo_mem_nhds hxbc.1 hxbc.2))

/-- **The derivative of order `m - 1` of the representation has derivative `u`.** For locally
integrable `u`, the derivative of order `m - 1` of `taylorRep m a d u` has derivative `u x` at
almost every `x` (for `m ≥ 1`, the `m`-th derivative is `u`). -/
theorem ae_hasDerivAt_iteratedDeriv_taylorRep {m : ℕ} (a : ℝ) (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : LocallyIntegrable u volume) :
    ∀ᵐ x, HasDerivAt (iteratedDeriv (m - 1) (taylorRep m a d u)) (u x) x := by
  have h := ae_all_iff.2 fun n : ℕ ↦ ae_hasDerivAt_iteratedDeriv_taylorRep_of_integrableOn
    (m := m) (a := a) (b := a - n) (c := a + n) d (hu.integrableOn_isCompact isCompact_Icc)
    ⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith [n.cast_nonneg (α := ℝ)]⟩
  filter_upwards [h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |x - a|
  have hn' := abs_lt.1 hn
  exact hx n ⟨by linarith [hn'.1], by linarith [hn'.2]⟩

/-- **Local `Lᵖ` bound on the integral remainder.** For `m ≥ 1` and `1 ≤ p ≤ ∞`, on the interval
`[a, b]` the representation of order `m` at `a` differs from its Taylor polynomial by at most
`(b - a)^m / (m - 1)!` times the `Lᵖ` norm of `u` on `[a, b]`. -/
theorem eLpNorm_taylorRep_sub_sum_le {m : ℕ} (hm : m ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ}
    (d : ℕ → ℝ) {u : ℝ → ℝ} (hu : IntegrableOn u (Icc a b)) :
    eLpNorm (fun x ↦ taylorRep m a d u x - ∑ j ∈ range m, d j * (x - a) ^ j / j !) p
        (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal ((b - a) ^ m / (m - 1)!) * eLpNorm u p (volume.restrict (Icc a b)) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp only [Nat.succ_sub_one]
  set μ := volume.restrict (Icc a b)
  set L := b - a
  have hL0 : 0 ≤ L := sub_nonneg.2 hab
  have hμ : μ univ = ENNReal.ofReal L := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have huab : IntervalIntegrable u volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hu
  have hbound : ∀ᵐ x ∂μ, ‖taylorRep (n + 1) a d u x -
      (∑ j ∈ range (n + 1), d j * (x - a) ^ j / j !)‖ ≤ L ^ n / n ! * ∫ s in a..b, |u s| :=
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx ↦ by
      simpa only [Real.norm_eq_abs, Nat.succ_sub_one] using
        abs_taylorRep_sub_sum_le_of_mem_Icc (n + 1) d huab hx)
  have hmeas : AEStronglyMeasurable (fun x ↦ taylorRep (n + 1) a d u x -
      ∑ j ∈ range (n + 1), d j * (x - a) ^ j / j !) μ := by
    have hc := continuousOn_taylorRep (n + 1) d (a := a) (b := b) (by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at hc
    exact (hc.sub (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
      measurableSet_Icc
  -- The `L¹` norm of `u` on `[a, b]` and its comparison with the `Lᵖ` norm.
  have hL1 : ENNReal.ofReal (∫ s in a..b, |u s|) = eLpNorm u 1 μ := by
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
    simp_rw [← Real.norm_eq_abs]
    exact ofReal_integral_norm_eq_lintegral_eNorm hu
  have hcomp : eLpNorm u 1 μ ≤ eLpNorm u p μ * μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp one_pos
  refine (eLpNorm_le_of_ae_bound hmeas hbound).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), hL1, hμ]
  calc ENNReal.ofReal L ^ p.toReal⁻¹ * (ENNReal.ofReal (L ^ n / n !) * eLpNorm u 1 μ)
      ≤ ENNReal.ofReal L ^ p.toReal⁻¹ * (ENNReal.ofReal (L ^ n / n !) *
          (eLpNorm u p μ * ENNReal.ofReal L ^ (1 - p.toReal⁻¹))) := by
        gcongr
        simpa [hμ] using hcomp
    _ = ENNReal.ofReal (L ^ n / n ! * (L ^ p.toReal⁻¹ * L ^ (1 - p.toReal⁻¹))) *
          eLpNorm u p μ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hL0 (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hL0 (sub_nonneg.2 ?_), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        · ring
        · rcases eq_or_ne p ⊤ with rfl | hpt
          · simp
          · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
    _ = ENNReal.ofReal (L ^ (n + 1) / n !) * eLpNorm u p μ := by
        rw [← Real.rpow_add' hL0 (by norm_num), add_sub_cancel, Real.rpow_one, pow_succ]
        ring_nf

/-- **Local polynomial approximation.** For `m ≥ 1`, `1 ≤ p ≤ ∞` and an interval `[α, β]`, if
`u` is integrable on `[α, β]` and between `a` and `α`, then some polynomial `P` of degree less
than `m` satisfies `‖taylorRep m a d u - P‖_{Lᵖ[α, β]} ≤ (β - α)^m / (m - 1)! ‖u‖_{Lᵖ[α, β]}`. -/
theorem exists_polynomial_eLpNorm_taylorRep_sub_le {m : ℕ} (hm : m ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a α β : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ} (huα : IntervalIntegrable u volume a α)
    (hu : IntegrableOn u (Icc α β)) :
    ∃ P : ℝ[X], P.natDegree < m ∧
      eLpNorm (fun x ↦ taylorRep m a d u x - P.eval x) p (volume.restrict (Icc α β)) ≤
        ENNReal.ofReal ((β - α) ^ m / (m - 1)!) * eLpNorm u p (volume.restrict (Icc α β)) := by
  set e : ℕ → ℝ := fun i ↦ taylorRep (m - i) a (fun j ↦ d (i + j)) u α
  refine ⟨∑ i ∈ range m, C (e i / i !) * (X - C α) ^ i, ?_, ?_⟩
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m - 1) fun i hi ↦ ?_)
      (Nat.sub_lt (Nat.pos_of_ne_zero hm) one_pos)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    rw [natDegree_X_sub_C, mul_one]
    exact Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)
  · refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (eLpNorm_taylorRep_sub_sum_le hm hp e hu)
    refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hux : IntervalIntegrable u volume α x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2
        (hu.mono_set (Icc_subset_Icc_right hx.2))
    dsimp only
    rw [taylorRep_eq_taylorRep hm d huα hux, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    ring

end TauCeti
