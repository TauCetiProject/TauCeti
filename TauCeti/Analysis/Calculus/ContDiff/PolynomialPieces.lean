/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Smooth functions that are polynomial on either side of a point

If a function `f : ℝ → ℝ` agrees with a polynomial `p` to the left of a point `y` and with a
polynomial `q` to the right of `y`, then the smoothness of `f` at `y` measures how closely the two
pieces agree there: if `f` is of class `C^r` at `y`, then the derivatives of `p` and `q` of order
at most `r` coincide at `y`, that is, `(X - y) ^ (r + 1)` divides `q - p`.

This is how the smoothness of a piecewise polynomial function, such as a spline or a B-spline,
becomes the divisibility condition on the jumps of its polynomial pieces that defines a space of
splines.

## Main results

* `ContDiffAt.X_sub_C_pow_dvd_sub`: if `f` is of class `C^r` at `y` and agrees with `p` on the
  left of `y` and with `q` on the right of `y`, then `(X - y) ^ (r + 1)` divides `q - p`.
-/

public section

open Polynomial Filter Set
open scoped Topology

/-- A function continuous at `y` that agrees with the polynomials `p` and `q` to the left and
to the right of `y` has `p y = q y`. -/
private theorem eval_eq_eval_of_continuousAt {f : ℝ → ℝ} {p q : ℝ[X]} {y : ℝ}
    (hf : ContinuousAt f y) (hp : f =ᶠ[𝓝[<] y] fun z => p.eval z)
    (hq : f =ᶠ[𝓝[>] y] fun z => q.eval z) : p.eval y = q.eval y := by
  have hp' : p.eval y = f y := tendsto_nhds_unique
    ((p.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hp.symm)
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
  have hq' : q.eval y = f y := tendsto_nhds_unique
    ((q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hq.symm)
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hp', hq']

/-- If `f` agrees with the polynomial `p` on a punctured one-sided neighbourhood `𝓝[s] y` of
`y` for an open set `s`, then the derivative of `f` agrees with the derivative of `p` there. -/
private theorem deriv_eventuallyEq_of_eventuallyEq {f : ℝ → ℝ} {p : ℝ[X]} {y : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hp : f =ᶠ[𝓝[s] y] fun z => p.eval z) :
    deriv f =ᶠ[𝓝[s] y] fun z => p.derivative.eval z := by
  filter_upwards [eventually_eventually_nhdsWithin.2 hp, self_mem_nhdsWithin] with z hz hzs
  rw [(hs.nhdsWithin_eq hzs ▸ hz : f =ᶠ[𝓝 z] fun w => p.eval w).deriv_eq, Polynomial.deriv]

/-- If `f` is of class `C^r` at `y` and agrees with `p` on the left of `y` and with `q` on the
right of `y`, then every derivative of `q - p` of order at most `r` vanishes at `y`. -/
private theorem isRoot_iterate_derivative_sub {r : ℕ} :
    ∀ {f : ℝ → ℝ} {p q : ℝ[X]} {y : ℝ}, ContDiffAt ℝ r f y → (f =ᶠ[𝓝[<] y] fun z => p.eval z) →
      (f =ᶠ[𝓝[>] y] fun z => q.eval z) → ∀ m ≤ r, (derivative^[m] (q - p)).IsRoot y := by
  induction r with
  | zero =>
    intro f p q y hf hp hq m hm
    rw [Nat.le_zero.1 hm, Function.iterate_zero_apply, IsRoot, eval_sub,
      eval_eq_eval_of_continuousAt hf.continuousAt hp hq, sub_self]
  | succ r ih =>
    intro f p q y hf hp hq m hm
    rcases m with _ | m
    · rw [Function.iterate_zero_apply, IsRoot, eval_sub,
        eval_eq_eval_of_continuousAt hf.continuousAt hp hq, sub_self]
    -- The derivative of `f` is of class `C^r` and agrees with `p'` and `q'` on either side.
    have hf' : ContDiffAt ℝ r (deriv f) y := by
      have h := (hf.fderiv_right_succ (n := r)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      simpa only [fderiv_apply_one_eq_deriv] using h
    rw [Function.iterate_succ_apply, derivative_sub]
    exact ih hf' (deriv_eventuallyEq_of_eventuallyEq isOpen_Iio hp)
      (deriv_eventuallyEq_of_eventuallyEq isOpen_Ioi hq) m (by omega)

/-- **Smooth gluing of polynomial pieces.** If `f : ℝ → ℝ` is of class `C^r` at `y` and agrees
with the polynomial `p` to the left of `y` and with the polynomial `q` to the right of `y`, then
`p` and `q` agree to order `r` at `y`: `(X - y) ^ (r + 1)` divides `q - p`. -/
theorem ContDiffAt.X_sub_C_pow_dvd_sub {f : ℝ → ℝ} {p q : ℝ[X]} {y : ℝ} {r : ℕ}
    (hf : ContDiffAt ℝ r f y) (hp : f =ᶠ[𝓝[<] y] fun z => p.eval z)
    (hq : f =ᶠ[𝓝[>] y] fun z => q.eval z) : (X - C y) ^ (r + 1) ∣ q - p := by
  by_cases h : q - p = 0
  · rw [h]
    exact dvd_zero _
  rw [← le_rootMultiplicity_iff h, Nat.add_one_le_iff,
    lt_rootMultiplicity_iff_isRoot_iterate_derivative h]
  exact isRoot_iterate_derivative_sub hf hp hq
