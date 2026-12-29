/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The derivative of a continuous argument

If a curve `f : ℝ → ℂ` is differentiable and nonzero at `x`, then every argument `φ` of `f` near `x`
that is continuous at `x` is differentiable there, with derivative `Im (f'(x) / f(x))`
(`HasDerivAt.of_eq_norm_mul_exp`). The same holds for derivatives within a set, for example at an
endpoint of an interval on which `f` is given (`HasDerivWithinAt.of_eq_norm_mul_exp`). This is the
pointwise counterpart of the integral formula for the variation of a continuous argument in
`TauCeti.Analysis.Contour.Argument.Variation`.
-/

public section

open Complex Filter Set Topology
open scoped Real

/-- **The derivative of a continuous argument, within a set.** If `f : ℝ → ℂ` is differentiable
within `s` and nonzero at `x ∈ s`, and `f = |f| e^{iφ}` near `x` in `s` with `φ` continuous within
`s` at `x`, then `φ` is differentiable within `s` at `x` with derivative `Im (f'(x) / f(x))`. -/
theorem HasDerivWithinAt.of_eq_norm_mul_exp {f : ℝ → ℂ} {f' : ℂ} {φ : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) (hx : x ∈ s) (h0 : f x ≠ 0) (hφ : ContinuousWithinAt φ s x)
    (h : ∀ᶠ y in 𝓝[s] x, f y = ‖f y‖ * cexp (I * φ y)) :
    HasDerivWithinAt φ (f' / f x).im s x := by
  -- Near `x`, `φ - φ(x)` is the imaginary part of `log (f / f(x))`.
  have h1 : HasDerivWithinAt (fun y ↦ log (f y / f x)) (f' / f x) s x := by
    simpa [h0] using (hf.div_const (f x)).clog_real (by simp [h0])
  have h2 : HasDerivWithinAt (fun y ↦ φ x + (log (f y / f x)).im) (f' / f x).im s x := by
    simpa using (imCLM.hasFDerivAt.comp_hasDerivWithinAt x h1).const_add (φ x)
  refine h2.congr_of_eventuallyEq_of_mem ?_ hx
  have hnear : ∀ᶠ y in 𝓝[s] x, |φ y - φ x| < π := by
    simpa [Real.dist_eq] using hφ.eventually (Metric.ball_mem_nhds _ Real.pi_pos)
  filter_upwards [h, hnear, hf.continuousWithinAt.eventually_ne h0] with y hy hπ hy0
  have hq : f y / f x = (‖f y‖ / ‖f x‖ : ℝ) * cexp ((φ y - φ x : ℝ) * I) := by
    conv_lhs => rw [hy, h.self_of_nhdsWithin hx]
    push_cast
    rw [mul_div_mul_comm, ← exp_sub]
    congr 2
    ring
  have hpos : 0 < ‖f y‖ / ‖f x‖ := div_pos (norm_pos_iff.2 hy0) (norm_pos_iff.2 h0)
  rw [hq, log_im, arg_ofReal_mul hpos, arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).2 ⟨(abs_lt.1 hπ).1, ?_⟩]
  · ring
  · linarith [(abs_lt.1 hπ).2]

/-- **The derivative of a continuous argument.** If `f : ℝ → ℂ` is differentiable and nonzero at
`x`, and `f = |f| e^{iφ}` near `x` with `φ` continuous at `x`, then `φ` is differentiable at `x`
with derivative `Im (f'(x) / f(x))`. -/
theorem HasDerivAt.of_eq_norm_mul_exp {f : ℝ → ℂ} {f' : ℂ} {φ : ℝ → ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (h0 : f x ≠ 0) (hφ : ContinuousAt φ x)
    (h : ∀ᶠ y in 𝓝 x, f y = ‖f y‖ * cexp (I * φ y)) : HasDerivAt φ (f' / f x).im x := by
  rw [← hasDerivWithinAt_univ] at hf ⊢
  exact hf.of_eq_norm_mul_exp (mem_univ x) h0 hφ.continuousWithinAt (by rwa [nhdsWithin_univ])
