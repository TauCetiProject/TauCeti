/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Winding.Integer
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# The logarithmic derivative along a segment with equal end values

If `f` is analytic and nonzero along the segment from `b` to `b + ω` and takes the same value at
its ends, then `ω ∫₀¹ (f′ / f)(b + t ω) dt` is `2πi` times an integer, the winding number about
`0` of the closed curve that `f` traces along the segment.

## Main results

* `TauCeti.Contour.exists_int_mul_integral_logDeriv_segment`: the integral of `ω f′ / f` along
  such a segment is `2πi` times an integer.
-/

public section

open Set Complex
open scoped Real

namespace TauCeti.Contour

/-- **The logarithmic derivative along a segment with equal end values.** If `f` takes the same
value at `b` and `b + ω` and is analytic and nonzero along the segment `t ↦ b + t ω`,
`t ∈ [0, 1]`, then `ω ∫₀¹ (f′ / f)(b + t ω) dt` is `2πi` times an integer: the winding number about
`0` of the closed curve that `f` traces along the segment. -/
theorem exists_int_mul_integral_logDeriv_segment {f : ℂ → ℂ} {b ω : ℂ} (hper : f (b + ω) = f b)
    (hfe : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (b + t * ω))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f (b + t * ω) ≠ 0) :
    ∃ n : ℤ, ω * ∫ t in (0 : ℝ)..1, logDeriv f (b + t * ω) = 2 * π * I * n := by
  let γ : ℝ → ℂ := fun t ↦ b + t * ω
  have hγd (t : ℝ) : HasDerivAt γ ω t := by
    simpa [γ] using ((hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const ω).const_add b
  have hγ : AbsolutelyContinuousOnInterval γ 0 1 :=
    (ContDiff.locallyLipschitz (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const) :
      ContDiff ℝ 1 γ)).absolutelyContinuousOnInterval 0 1
  have hw := hγ.windingNumber_comp_eq_integral_logDeriv (h := f)
    (fun t ht ↦ hfe t (by simpa using ht)) (fun t ht ↦ hne t (by simpa using ht))
  simp only [(hγd _).deriv, smul_eq_mul] at hw
  obtain ⟨n, hn⟩ := exists_int_windingNumber_of_closed (γ := f ∘ γ) (w := 0) (a := 0) (b := 1)
    (P := ∅) (by simp [γ, hper]) countable_empty
    (fun t ht ↦ (ContinuousAt.comp (g := f) (f := γ) (hfe t (by simpa using ht)).continuousAt
      (hγd t).continuousAt).continuousWithinAt)
    (fun t ht ↦ ((hfe t ⟨by simpa using ht.1.1.le, by simpa using ht.1.2.le⟩).differentiableAt
      |>.restrictScalars ℝ).comp t (hγd t).differentiableAt)
    (fun t ht ↦ hne t (by simpa using ht))
  refine ⟨n, ?_⟩
  rw [hn] at hw
  rw [← intervalIntegral.integral_const_mul, hw, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero,
    one_mul]

end TauCeti.Contour
