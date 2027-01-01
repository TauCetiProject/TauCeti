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
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Calculus.Deriv.PositivePart

/-!
# Smooth functions that are polynomial on either side of a point

If a function `f : ℝ → ℝ` agrees with a polynomial `p` to the left of a point `y` and with a
polynomial `q` to the right of `y`, then the smoothness of `f` at `y` measures how closely the two
pieces agree there: if `f` is of class `C^r` at `y`, then the derivatives of `p` and `q` of order
at most `r` coincide at `y`, that is, `(X - y) ^ (r + 1)` divides `q - p`. Conversely, if
`(X - y) ^ (r + 1)` divides `q - p` and `f` also agrees with `q` at `y` itself, then `f` is of
class `C^r` at `y`.

This is how the smoothness of a piecewise polynomial function, such as a spline or a B-spline,
becomes the divisibility condition on the jumps of its polynomial pieces that defines a space of
splines.

## Main results

* `ContDiffAt.X_sub_C_pow_dvd_sub`: if `f` is of class `C^r` at `y` and agrees with `p` on the
  left of `y` and with `q` on the right of `y`, then `(X - y) ^ (r + 1)` divides `q - p`.
* `Filter.EventuallyEq.contDiffAt_iff_X_sub_C_pow_dvd_sub`: if `f` agrees with `p` on the left of
  `y` and with `q` at `y` and on its right, then `f` is of class `C^r` at `y` if and only if
  `(X - y) ^ (r + 1)` divides `q - p`.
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
    -- The derivative of a polynomial function is the polynomial function of its derivative.
    have hderiv (p : ℝ[X]) : (deriv fun z => p.eval z) = fun z => p.derivative.eval z :=
      funext fun _ => Polynomial.deriv p
    rw [Function.iterate_succ_apply, derivative_sub]
    exact ih hf' (hderiv p ▸ hp.deriv_of_isOpen isOpen_Iio)
      (hderiv q ▸ hq.deriv_of_isOpen isOpen_Ioi) m (by omega)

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

/-- **Smoothness of a piecewise polynomial function.** Let `f : ℝ → ℝ` agree with the polynomial
`p` to the left of `y`, and with the polynomial `q` at `y` and to the right of `y`. Then `f` is of
class `C^r` at `y` if and only if `(X - y) ^ (r + 1)` divides `q - p`. -/
theorem Filter.EventuallyEq.contDiffAt_iff_X_sub_C_pow_dvd_sub {f : ℝ → ℝ} {p q : ℝ[X]} {y : ℝ}
    {r : ℕ} (hp : f =ᶠ[𝓝[<] y] fun z => p.eval z) (hq : f =ᶠ[𝓝[≥] y] fun z => q.eval z) :
    ContDiffAt ℝ r f y ↔ (X - C y) ^ (r + 1) ∣ q - p := by
  refine ⟨fun hf => hf.X_sub_C_pow_dvd_sub hp
    (hq.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)), fun ⟨g, hg⟩ => ?_⟩
  have hsmooth (p : ℝ[X]) : ContDiff ℝ r fun z => p.eval z := by
    simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) r
  -- Near `y`, `f` is `p` plus a multiple of the truncated power `max (z - y) 0 ^ (r + 1)`.
  have h : ContDiff ℝ r fun z => p.eval z + max (z - y) 0 ^ (r + 1) * g.eval z :=
    (hsmooth p).add (((TauCeti.contDiff_max_zero_pow r.lt_succ_self).comp
      (contDiff_id.sub contDiff_const)).mul (hsmooth g))
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  rw [← nhdsLT_sup_nhdsGE, EventuallyEq, eventually_sup]
  constructor
  · filter_upwards [hp, self_mem_nhdsWithin] with z hz hzy
    simp [hz, max_eq_right (sub_nonpos.2 (le_of_lt hzy))]
  · filter_upwards [hq, self_mem_nhdsWithin] with z hz hzy
    have hgz := congrArg (eval z) hg
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hgz
    rw [hz, max_eq_left (sub_nonneg.2 hzy), ← hgz, add_sub_cancel]
