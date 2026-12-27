/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The incomplete Gamma functions on the real line

For a positive real parameter and a nonnegative real argument, the complex lower and regularized
incomplete Gamma functions of `TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower` agree with
Tau Ceti's real `TauCeti.lowerIncompleteGamma` and `TauCeti.regularizedGamma`. For real `a`, the
real part of the upper function `Γ(a, x)` is a function of `x > 0` with derivative
`-x^{a-1} e^{-x}` and limit `0` at infinity.

## Main results

* `Complex.lowerIncompleteGamma_ofReal`: `γ(s, x)` is the real `TauCeti.lowerIncompleteGamma s x`
  for `0 < s` and `0 ≤ x`;
* `Complex.regularizedGamma_ofReal`: `P(s, x)` is the real `TauCeti.regularizedGamma s x` for
  `0 < s` and `0 ≤ x`;
* `Complex.upperIncompleteGamma_ofReal_re_eq_sub`: the real part of `Γ(s, x)` is
  `Γ(s) - γ(s, x)` for `0 < s` and `0 ≤ x`;
* `Complex.hasDerivAt_upperIncompleteGamma_ofReal_re` and
  `Complex.tendsto_upperIncompleteGamma_ofReal_re_atTop`: the derivative and the limit at infinity
  of the real part of `Γ(a, x)`, for every real `a`.

For every real parameter and nonnegative argument, `P` and the upper function are real:
`Complex.regularizedGamma_ofReal_im` in `TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower`,
and `Complex.upperIncompleteGamma_ofReal_im`, with the real tail integral
`Complex.upperIncompleteGamma_ofReal_eq_ofReal_integral`, in
`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper`. The reality of Tricomi's `γ*(a, x)` for
real `a` and `x` is `Complex.tricomiIncompleteGamma_ofReal_im`.

## References

* NIST Digital Library of Mathematical Functions, §§8.2, 8.8, <https://dlmf.nist.gov/8.2>.

The proofs of the first two results are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/IncompleteGamma/Regularized.lean`, and
restated on Tau Ceti's definitions.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Complex

/-- For `0 < s` and `0 ≤ x`, the complex lower incomplete Gamma function `γ(s, x)` is Tau Ceti's
real `TauCeti.lowerIncompleteGamma s x`. -/
theorem lowerIncompleteGamma_ofReal {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    lowerIncompleteGamma s x = (TauCeti.lowerIncompleteGamma s x : ℂ) := by
  rw [lowerIncompleteGamma_ofReal_eq_partialGamma s (by simpa using hs) hx,
    TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma hx]

/-- For `0 < s` and `0 ≤ x`, the complex regularized Gamma function `P(s, x)` is Tau Ceti's real
`TauCeti.regularizedGamma s x`. -/
theorem regularizedGamma_ofReal {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    regularizedGamma s x = (TauCeti.regularizedGamma s x : ℂ) := by
  have hG : Gamma (s : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hs)
  have h := lowerIncompleteGamma_ofReal hs hx
  rw [lowerIncompleteGamma_def] at h
  rw [TauCeti.regularizedGamma_eq_div, ofReal_div, ← h, ← Gamma_ofReal, mul_div_cancel_left₀ _ hG]

/-- For `0 < s` and `0 ≤ x`, the real part of `Γ(s, x)` is `Γ(s) - γ(s, x)`, with Tau Ceti's real
`TauCeti.lowerIncompleteGamma s x`. -/
theorem upperIncompleteGamma_ofReal_re_eq_sub {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (upperIncompleteGamma s x).re = Real.Gamma s - TauCeti.lowerIncompleteGamma s x := by
  have h := congrArg re (partialGamma_add_upperIncompleteGamma (a := s) (by simpa using hs) hx)
  rw [← TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma hx, add_re, ofReal_re, Gamma_ofReal,
    ofReal_re] at h
  linarith

/-- For real `a` and `0 < x`, the derivative of `Γ(a, ·)` at `x` is `-x^{a-1} e^{-x}`, in real
form (DLMF 8.8.13). -/
theorem hasDerivAt_upperIncompleteGamma_ofReal_re (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (upperIncompleteGamma a y).re) (-(x ^ (a - 1) * Real.exp (-x))) x := by
  refine (hasDerivAt_upperIncompleteGamma (ofReal_mem_slitPlane.2 hx) a).real_of_complex.congr_deriv
    ?_
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_cpow hx.le, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul,
    ← ofReal_neg, ofReal_re]

/-- For real `a`, `Γ(a, x) → 0` as `x → +∞`, in real form. -/
theorem tendsto_upperIncompleteGamma_ofReal_re_atTop (a : ℝ) :
    Tendsto (fun x : ℝ => (upperIncompleteGamma a x).re) atTop (𝓝 0) := by
  refine (MeasureTheory.tendsto_integral_Ioi_zero (μ := MeasureTheory.volume)
    (f := fun t : ℝ => t ^ (a - 1) * Real.exp (-t)) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [upperIncompleteGamma_ofReal_eq_ofReal_integral a hx, ofReal_re, id]

end Complex
