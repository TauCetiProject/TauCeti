/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Calculus of time primitives

A function `a : ℝ≥0 → ℝ` with `a s = a 0 + ∫₀ˢ a' r dr` for all `s ≤ t`, where `a'` is integrable on
the horizon `t`, is a primitive of `a'` up to the time `t`. Such functions are differentiable
only at almost every time, but they satisfy the product rule, and the exponential of a primitive is
again a primitive. These are the pathwise rules for the finite-variation parts of Itô processes.

## Main results

* `TauCeti.Probability.mul_eq_add_integral_timeMeasure`: the product of two primitives.
* `TauCeti.Probability.exp_integral_timeMeasure_eq`: the exponential of a primitive.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti.Probability

/-- **The product rule for time primitives.** If `a` and `d` are primitives up to the time `t` of
`a'` and `d'`, which are integrable on the horizon `t`, then
`a t * d t = a 0 * d 0 + ∫₀ᵗ (a' s * d s + a s * d' s) ds`. -/
theorem mul_eq_add_integral_timeMeasure {a a' d d' : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ha' : Integrable a' (timeMeasure t)) (hd' : Integrable d' (timeMeasure t))
    (ha : ∀ s ≤ t, a s = a 0 + ∫ r, a' r ∂timeMeasure s)
    (hd : ∀ s ≤ t, d s = d 0 + ∫ r, d' r ∂timeMeasure s) :
    a t * d t = a 0 * d 0 + ∫ s, (a' s * d s + a s * d' s) ∂timeMeasure t := by
  have h0 : (0 : ℝ) ∈ uIcc (0 : ℝ) t := left_mem_uIcc
  -- On `[0, t]` each of the two functions is a constant plus an interval integral.
  have heq {f f' : ℝ≥0 → ℝ} (hf : ∀ s ≤ t, f s = f 0 + ∫ r, f' r ∂timeMeasure s) {x : ℝ}
      (hx : x ∈ uIcc (0 : ℝ) t) : f 0 + ∫ r in (0 : ℝ)..x, f' r.toNNReal = f x.toNNReal := by
    rw [uIcc_of_le t.coe_nonneg] at hx
    rw [hf x.toNNReal (Real.toNNReal_le_iff_le_coe.2 hx.2), integral_timeMeasure,
      Real.coe_toNNReal x hx.1]
  have hac {f' : ℝ≥0 → ℝ} (hi : Integrable f' (timeMeasure t)) (c : ℝ) :
      AbsolutelyContinuousOnInterval (fun x ↦ c + ∫ r in (0 : ℝ)..x, f' r.toNNReal) 0 t :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
      ((integrable_timeMeasure_iff.1 hi).absolutelyContinuousOnInterval_intervalIntegral' h0)
  have hder {f' : ℝ≥0 → ℝ} (hi : Integrable f' (timeMeasure t)) (c : ℝ) :
      ∀ᵐ x, x ∈ uIoc (0 : ℝ) t →
        HasDerivAt (fun x ↦ c + ∫ r in (0 : ℝ)..x, f' r.toNNReal) (f' x.toNNReal) x := by
    filter_upwards [(integrable_timeMeasure_iff.1 hi).ae_hasDerivAt_integral] with x hx hmem
    exact (hx (uIoc_subset_uIcc hmem) 0 h0).const_add c
  have h := ((hac ha' (a 0)).fun_mul (hac hd' (d 0))).integral_eq_sub_of_ae_hasDerivAt (by
    filter_upwards [hder ha' (a 0), hder hd' (d 0)] with x h1 h2 hmem
    exact (h1 hmem).fun_mul (h2 hmem))
  simp only [heq ha right_mem_uIcc, heq hd right_mem_uIcc, intervalIntegral.integral_same,
    add_zero, Real.toNNReal_coe] at h
  rw [integral_timeMeasure, ← sub_eq_iff_eq_add', ← h]
  exact intervalIntegral.integral_congr fun x hx ↦ by simp only [heq ha hx, heq hd hx]

/-- **The exponential of a time primitive.** If `c` is integrable on the horizon `t`, then
`exp (∫₀ᵗ c s ds) = 1 + ∫₀ᵗ c s * exp (∫₀ˢ c r dr) ds`. -/
theorem exp_integral_timeMeasure_eq {c : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hc : Integrable c (timeMeasure t)) :
    Real.exp (∫ s, c s ∂timeMeasure t) =
      1 + ∫ s, c s * Real.exp (∫ r, c r ∂timeMeasure s) ∂timeMeasure t := by
  have hi := integrable_timeMeasure_iff.1 hc
  have h := hi.integral_fderiv_apply_eq_sub_of_eq_add_integral
    (γ := fun x ↦ ∫ r in (0 : ℝ)..x, c r.toNNReal) (by simp) (Real.contDiff_exp (n := 1))
    left_mem_uIcc right_mem_uIcc
  simp only [intervalIntegral.integral_same, Real.exp_zero] at h
  rw [integral_timeMeasure, integral_timeMeasure, ← sub_eq_iff_eq_add', ← h]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hx
  simp [integral_timeMeasure, Real.coe_toNNReal x hx.1, Real.deriv_exp]

end TauCeti.Probability
