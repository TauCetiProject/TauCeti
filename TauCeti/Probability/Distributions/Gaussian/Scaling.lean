/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Analysis.Calculus.PowerGrowth

/-!
# Differential comparison with Gaussian strips

Write `Φ` and `φ` for the standard Gaussian distribution function and density. For a
differentiable function `F : (0, ∞) → (-1, 1)`, put
`a(t) = Φ⁻¹ ((1 + F(t)) / 2)`, so that `F(t) = 2 Φ(a(t)) - 1`.
This file characterizes monotonicity of `a(t) / t` by the differential inequality
`2 a(t) φ(a(t)) ≤ t F'(t)`, and integrates it to compare `F` with
`t ↦ 2 Φ(t a(1)) - 1` on both sides of one.

When `F(t)` is the Gaussian mass of a dilated symmetric convex set, `a(t)` is the half-width
of the centered strip of the same mass. The differential inequality follows from an
inradius-weighted perimeter estimate and the comparison of enlargement with dilation.
The results here isolate the subsequent one-variable argument; they do not assume any
convexity of `F`.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace DifferentiableOn

/-- The inverse strip coordinate divided by scale is nondecreasing exactly when `F` satisfies
the strip differential inequality. The range `(-1, 1)` is the range of `a ↦ 2 Φ(a) - 1`;
in particular, the statement applies to mass functions taking values in `(0, 1)`. -/
theorem monotoneOn_gaussianQuantile_div_iff {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Ioi 0))
    (hFrange : ∀ t ∈ Ioi 0, F t ∈ Ioo (-1) 1) :
    let a := fun t ↦ (gaussianReal 0 1).quantile ((1 + F t) / 2)
    MonotoneOn (fun t ↦ a t / t) (Ioi 0) ↔
      ∀ t ∈ Ioi 0, 2 * a t * gaussianPDFReal 0 1 (a t) ≤ t * deriv F t := by
  intro a
  have hq (t : ℝ) (ht : t ∈ Ioi 0) : (1 + F t) / 2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hl, hu⟩ := hFrange t ht
    constructor <;> linarith
  have hd (t : ℝ) (ht : t ∈ Ioi 0) :
      HasDerivAt a ((gaussianPDFReal 0 1 (a t))⁻¹ * (deriv F t / 2)) t := by
    have hf := (hF t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)
    exact (hasDerivAt_quantile_gaussianReal 0 1 (hq t ht)).comp t
      ((hf.hasDerivAt.const_add 1).div_const 2)
  have hsign (t : ℝ) :
      a t ≤ t * ((gaussianPDFReal 0 1 (a t))⁻¹ * (deriv F t / 2)) ↔
        2 * a t * gaussianPDFReal 0 1 (a t) ≤ t * deriv F t := by
    have hp := gaussianPDFReal_pos 0 1 (a t) one_ne_zero
    rw [inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro hm t ht
    apply (hsign t).1
    have hnonneg : 0 ≤ deriv (fun t ↦ a t / t) t := by
      rw [← derivWithin_of_isOpen isOpen_Ioi ht]
      exact hm.derivWithin_nonneg
    rw [((hd t ht).fun_div (hasDerivAt_id' t) (ne_of_gt ht)).deriv,
      le_div_iff₀ (sq_pos_of_pos ht), zero_mul, sub_nonneg] at hnonneg
    nlinarith
  · intro hm
    simpa only [Real.rpow_one] using
      TauCeti.monotoneOn_div_rpow_of_mul_le_mul_deriv (α := 1) (convex_Ioi 0)
        (fun _ ht ↦ ht) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd t (interior_subset ht))
        (fun t ht ↦ by
          simpa only [one_mul] using (hsign t).2 (hm t (interior_subset ht)))

/-- Integrating the Gaussian strip differential inequality compares any two positive scales.
For mass functions, the strip matched at the smaller scale has at most the mass at the
larger scale. -/
theorem cdf_mul_gaussianQuantile_le_of_differential_inequality {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Ioi 0))
    (hFrange : ∀ t ∈ Ioi 0, F t ∈ Ioo (-1) 1)
    (h : ∀ t ∈ Ioi 0,
      2 * (gaussianReal 0 1).quantile ((1 + F t) / 2) *
          gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile ((1 + F t) / 2)) ≤
        t * deriv F t)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    2 * cdf (gaussianReal 0 1)
      (t / s * (gaussianReal 0 1).quantile ((1 + F s) / 2)) - 1 ≤ F t := by
  have ht := hs.trans_le hst
  have hm := (hF.monotoneOn_gaussianQuantile_div_iff hFrange).2 h hs ht hst
  have hq : t / s * (gaussianReal 0 1).quantile ((1 + F s) / 2) ≤
      (gaussianReal 0 1).quantile ((1 + F t) / 2) := by
    rw [div_le_div_iff₀ hs ht] at hm
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith
  have hr := hFrange t ht
  have hlevel : (1 + F t) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc := (monotone_cdf (gaussianReal 0 1)) hq
  rw [cdf_quantile_gaussianReal 0 one_ne_zero hlevel] at hc
  linarith

/-- The complementary comparison of positive scales. For mass functions, a strip matched at
the larger scale has at least the mass at the smaller scale. Together with
`DifferentiableOn.cdf_mul_gaussianQuantile_le_of_differential_inequality`, this gives both
directions of strip comparison about any reference scale. -/
theorem le_cdf_mul_gaussianQuantile_of_differential_inequality {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Ioi 0))
    (hFrange : ∀ t ∈ Ioi 0, F t ∈ Ioo (-1) 1)
    (h : ∀ t ∈ Ioi 0,
      2 * (gaussianReal 0 1).quantile ((1 + F t) / 2) *
          gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile ((1 + F t) / 2)) ≤
        t * deriv F t)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    F s ≤ 2 * cdf (gaussianReal 0 1)
      (s / t * (gaussianReal 0 1).quantile ((1 + F t) / 2)) - 1 := by
  have ht := hs.trans_le hst
  have hm := (hF.monotoneOn_gaussianQuantile_div_iff hFrange).2 h hs ht hst
  have hq : (gaussianReal 0 1).quantile ((1 + F s) / 2) ≤
      s / t * (gaussianReal 0 1).quantile ((1 + F t) / 2) := by
    rw [div_le_div_iff₀ hs ht] at hm
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith
  have hr := hFrange s hs
  have hlevel : (1 + F s) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc := (monotone_cdf (gaussianReal 0 1)) hq
  rw [cdf_quantile_gaussianReal 0 one_ne_zero hlevel] at hc
  linarith

end DifferentiableOn
