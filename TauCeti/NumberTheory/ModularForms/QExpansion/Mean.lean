/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.NumberTheory.ModularForms.QExpansion.BigO

/-!
# The mean of a periodic function along a horocycle

Let `f` be a holomorphic function on the upper half-plane which has period `h > 0` and is bounded
at `i∞`. Its mean over one period along any horizontal line is the constant term of its
`q`-expansion, that is, its value at `i∞`. The function vanishes at `i∞` exactly when this value
is zero.

## Main results

* `TauCeti.UpperHalfPlane.intervalAverage_vadd_eq_valueAtInfty`: the mean over a period.
* `TauCeti.UpperHalfPlane.isZeroAtImInfty_iff_valueAtInfty_eq_zero`: the vanishing criterion.
-/

public section

open Complex MeasureTheory UpperHalfPlane
open scoped Manifold

namespace TauCeti.UpperHalfPlane

variable {f : ℍ → ℂ} {h : ℝ}

/-- **The mean over a period is the value at `i∞`.** Let `f` be holomorphic on the upper half-plane,
of period `h > 0` and bounded at `i∞`. The mean of `t ↦ f (t + z)` over `[0, h]` is the constant
term of the `q`-expansion of `f`, for every `z`. -/
theorem intervalAverage_vadd_eq_valueAtInfty (hh : 0 < h) (hper : ∀ τ : ℍ, f (h +ᵥ τ) = f τ)
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) (z : ℍ) :
    ⨍ t in (0 : ℝ)..h, f (t +ᵥ z) = valueAtInfty f := by
  have hper' := periodic_comp_ofComplex_iff.2 hper
  -- The mean over the period starting at the real part of `z`.
  let g : ℝ → ℂ := fun t ↦ f (ofComplex (t + z.im * I))
  have hg : Function.Periodic g h := fun t ↦ by
    have := hper' (t + z.im * I)
    simp only [Function.comp_apply] at this
    simp only [g, ofReal_add, add_right_comm _ (h : ℂ), this]
  have hfg (t : ℝ) : f (t +ᵥ z) = g (z.re + t) := by
    have hz : ((z.re + t : ℝ) : ℂ) + z.im * I = ((t +ᵥ z : ℍ) : ℂ) := by
      rw [coe_vadd, ofReal_add, add_right_comm, ← coe_re, ← coe_im, Complex.re_add_im, add_comm]
    simp only [g, hz, ofComplex_apply]
  have hint : ∫ t in (0 : ℝ)..h, f (t +ᵥ z) = ∫ t in (0 : ℝ)..h, g t := by
    simp only [hfg]
    rw [intervalIntegral.integral_comp_add_left (fun t ↦ g t), add_zero,
      hg.intervalIntegral_add_eq z.re 0, zero_add]
  have hcoeff := (qExpansion_coeff_zero hh (analyticAt_cuspFunction_zero hh hper' hf hb)
    hper').symm.trans (qExpansion_coeff_eq_intervalIntegral hh hper' hf hb 0 z.im_pos)
  rw [hcoeff, interval_average_eq, hint, sub_zero, real_smul, ofReal_inv, one_div]
  refine congrArg _ (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have ht : 0 < ((t : ℂ) + z.im * I).im := by simpa using z.im_pos
  simp only [g, pow_zero, div_one, one_mul, ofComplex_apply_of_im_pos ht]

/-- A holomorphic function on the upper half-plane, of period `h > 0` and bounded at `i∞`, vanishes
at `i∞` exactly when its value there is zero. -/
theorem isZeroAtImInfty_iff_valueAtInfty_eq_zero (hh : 0 < h) (hper : ∀ τ : ℍ, f (h +ᵥ τ) = f τ)
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) : IsZeroAtImInfty f ↔ valueAtInfty f = 0 := by
  refine ⟨IsZeroAtImInfty.valueAtInfty_eq_zero, fun h0 ↦ ?_⟩
  have hper' := periodic_comp_ofComplex_iff.2 hper
  have hlim := tendsto_valueAtInfty hh hper' (analyticAt_cuspFunction_zero hh hper' hf hb)
  rwa [h0] at hlim

end TauCeti.UpperHalfPlane
