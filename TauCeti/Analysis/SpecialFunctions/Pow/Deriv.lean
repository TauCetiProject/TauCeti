/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Derivatives of power-logarithm products

Away from zero, differentiating the product of a real or complex power with the real natural
logarithm yields `(r * log x + 1) * x ^ (r - 1)`. Because both `Real.hasDerivAt_log` and
`Real.hasDerivAt_rpow_const` / `hasDerivAt_ofReal_cpow_const` hold at every nonzero real point,
no sign restriction on `x` is needed; the case `r = 0` also holds without extra hypothesis since
`(x : ℂ) ^ 0 = 1` and `(x : ℂ) ^ (-1) = x⁻¹`.

These identities arise directly as antiderivatives when integrating by parts against logarithmic
weights, for instance in Abel summation of Dirichlet-series derivatives and in evaluating
improper integrals of `t ^ a * log t`.

We also differentiate a complex power `(a - x) ^ s` along the real line, for complex `a`.

## Main results

* `Real.hasDerivAt_rpow_mul_log`: derivative of `y ↦ y ^ r * Real.log y` for any `r : ℝ` and
  `x ≠ 0`.
* `Complex.hasDerivAt_ofReal_cpow_mul_log`: derivative of `y ↦ (y : ℂ) ^ r * Real.log y` for any
  `r : ℂ` and `x ≠ 0`.
* `Complex.hasDerivAt_const_sub_ofReal_cpow_const`: derivative of `x ↦ (a - x) ^ s` in the real
  variable `x`, for `a s : ℂ`, at every real `t ≠ a`, also where `a - t` is on the branch cut.
-/

public section

namespace Real

/-- For any real exponent `r` and nonzero `x : ℝ`, the derivative of `y ↦ y ^ r * log y` at `x`
is `(r * log x + 1) * x ^ (r - 1)`. -/
theorem hasDerivAt_rpow_mul_log (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ y ^ r * Real.log y) ((r * Real.log x + 1) * x ^ (r - 1)) x := by
  have hpow := Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl hx)
  have hlog := Real.hasDerivAt_log hx
  refine (hpow.mul hlog).congr_deriv ?_
  have hinv : x ^ r * x⁻¹ = x ^ (r - 1) := by
    rw [Real.rpow_sub_one hx, div_eq_mul_inv]
  rw [hinv]
  ring

end Real

namespace Complex

/-- For any complex exponent `r` and nonzero `x : ℝ`, the derivative of
`y ↦ (y : ℂ) ^ r * log y` at `x` is `(r * log x + 1) * (x : ℂ) ^ (r - 1)`. -/
theorem hasDerivAt_ofReal_cpow_mul_log (r : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ r * Real.log y)
      ((r * Real.log x + 1) * (x : ℂ) ^ (r - 1)) x := by
  have hlog : HasDerivAt (fun y : ℝ ↦ (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx).ofReal_comp
  rcases eq_or_ne r 0 with rfl | hr
  · simpa [Complex.cpow_neg_one] using hlog
  · have hpow := hasDerivAt_ofReal_cpow_const hx hr
    refine (hpow.mul hlog).congr_deriv ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hinv : (x : ℂ) ^ r * ((x⁻¹ : ℝ) : ℂ) = (x : ℂ) ^ (r - 1) := by
      rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxC,
        ← sub_eq_add_neg]
    rw [hinv]
    ring

/-- For a complex `a` and a real `t ≠ a`, the function `x ↦ (a - x) ^ s` of the real variable `x`
has derivative `-s (a - t) ^ (s - 1)` at `t`. This includes the case that `a - t` is a negative
real number, on the branch cut of the power. -/
theorem hasDerivAt_const_sub_ofReal_cpow_const {a : ℂ} {t : ℝ} (h : a ≠ t) (s : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (a - x) ^ s) (-(s * (a - t) ^ (s - 1))) t := by
  by_cases hs : a - t ∈ slitPlane
  · simpa using ((hasDerivAt_id (t : ℂ)).const_sub a |>.cpow_const (c := s) hs).comp_ofReal
  -- Otherwise `a` is real and `a < t`.
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa using hasDerivAt_const t (1 : ℂ)
  have him : a.im = 0 := by
    by_contra him
    exact hs (mem_slitPlane_iff.mpr (.inr (by simpa using him)))
  obtain ⟨b, rfl⟩ : ∃ b : ℝ, a = b := ⟨a.re, Complex.ext (by simp) (by simpa using him)⟩
  have hbt : b - t ≠ 0 := sub_ne_zero.mpr fun hbt ↦ h (congrArg _ hbt)
  simpa [Function.comp_def] using
    (hasDerivAt_ofReal_cpow_const hbt hs0).scomp t ((hasDerivAt_id t).const_sub b)

end Complex
