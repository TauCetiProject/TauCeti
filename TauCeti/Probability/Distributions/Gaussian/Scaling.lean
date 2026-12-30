/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Analysis.Calculus.PowerGrowth

/-!
# Comparison with Gaussian strips

Write `Φ` and `φ` for the standard Gaussian distribution function and density. For a
continuous function `F : D → (-1, 1)` on a convex set of positive reals,
differentiable on its interior, put
`a(t) = Φ⁻¹ ((1 + F(t)) / 2)`, so that `F(t) = 2 Φ(a(t)) - 1`.
This file characterizes monotonicity of `a(t) / t` by the differential inequality
`2 a(t) φ(a(t)) ≤ t F'(t)`, and integrates it to compare `F` with
`t ↦ 2 Φ(t a(1)) - 1` on both sides of one.

When `F(t)` is the Gaussian mass of a dilated symmetric convex set, `a(t)` is the half-width
of the centered strip of the same mass. The differential inequality follows from an
inradius-weighted perimeter estimate and the comparison of enlargement with dilation.
The results here isolate the subsequent one-variable argument; they do not assume any
convexity of `F`.

For any nonnegative profile on positive scales,
`TauCeti.Probability.gaussianReal_single_crossing_iff_strip_comparison` characterizes
comparison with each matched strip by single crossing, without regularity assumptions.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Theorem 1 and Corollary 3.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

namespace TauCeti

private lemma strip_cdf_comparisons {x y : ℝ} (hy : y ∈ Ioo (-1) 1) :
    (x ≤ (gaussianReal 0 1).quantile ((1 + y) / 2) →
      2 * cdf (gaussianReal 0 1) x - 1 ≤ y) ∧
    ((gaussianReal 0 1).quantile ((1 + y) / 2) ≤ x →
      y ≤ 2 * cdf (gaussianReal 0 1) x - 1) := by
  have hlevel : (1 + y) / 2 ∈ Ioo (0 : ℝ) 1 := by
    simpa using ((strictMono_id.const_add (1 : ℝ)).div_const two_pos).mapsTo_Ioo hy
  constructor <;> intro h <;>
    have hc := (monotone_cdf (gaussianReal 0 1)) h <;>
    rw [cdf_quantile_gaussianReal 0 one_ne_zero hlevel] at hc <;> linarith

end TauCeti

namespace DifferentiableOn

/-- The inverse strip coordinate divided by scale is nondecreasing exactly when `F` satisfies
the strip differential inequality on the interior of a convex set of positive reals.
Only continuity is required at boundary points. The range `(-1, 1)` is the range of
`a ↦ 2 Φ(a) - 1`; in particular, the statement applies to mass functions taking values in
`(0, 1)`. -/
theorem monotoneOn_quantile_gaussianReal_div_iff {F : ℝ → ℝ} {D : Set ℝ}
    (hF : DifferentiableOn ℝ F (interior D))
    (hD : Convex ℝ D) (hpos : ∀ t ∈ D, 0 < t) (hFc : ContinuousOn F D)
    (hFrange : ∀ t ∈ D, F t ∈ Ioo (-1) 1) :
    let a := fun t ↦ (gaussianReal 0 1).quantile ((1 + F t) / 2)
    MonotoneOn (fun t ↦ a t / t) D ↔
      ∀ t ∈ interior D, 2 * a t * gaussianPDFReal 0 1 (a t) ≤ t * deriv F t := by
  intro a
  have hq (t : ℝ) (ht : t ∈ D) : (1 + F t) / 2 ∈ Ioo (0 : ℝ) 1 := by
    simpa using
      ((strictMono_id.const_add (1 : ℝ)).div_const two_pos).mapsTo_Ioo (hFrange t ht)
  have hd (t : ℝ) (ht : t ∈ interior D) :
      HasDerivAt a ((gaussianPDFReal 0 1 (a t))⁻¹ * (deriv F t / 2)) t := by
    have hf := (hF t ht).differentiableAt (isOpen_interior.mem_nhds ht)
    exact (hasDerivAt_quantile_gaussianReal 0 1 (hq t (interior_subset ht))).comp t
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
      rw [← derivWithin_of_isOpen isOpen_interior ht]
      exact (hm.mono interior_subset).derivWithin_nonneg
    rw [((hd t ht).fun_div (hasDerivAt_id' t) (hpos t (interior_subset ht)).ne').deriv,
      le_div_iff₀ (sq_pos_of_pos (hpos t (interior_subset ht))), zero_mul, sub_nonneg] at hnonneg
    nlinarith
  · intro hm
    simpa only [Real.rpow_one] using
      TauCeti.monotoneOn_div_rpow_of_mul_le_mul_deriv (f := a) (α := 1) hD hpos
        (fun t ht ↦ (hasDerivAt_quantile_gaussianReal 0 1 (hq t ht)).continuousAt
          |>.comp_continuousWithinAt (f := fun t ↦ (1 + F t) / 2)
            (((continuousOn_const.add hFc).div_const 2) t ht))
        hd (fun t ht ↦ by simpa only [one_mul] using (hsign t).2 (hm t ht))

private lemma quantile_gaussianReal_div_le_div_of_le_mul_deriv
    {F : ℝ → ℝ} {s t : ℝ} (hF : DifferentiableOn ℝ F (Ioo s t))
    (hFc : ContinuousOn F (Icc s t)) (hFrange : ∀ r ∈ Icc s t, F r ∈ Ioo (-1) 1)
    (h : ∀ r ∈ Ioo s t,
      2 * (gaussianReal 0 1).quantile ((1 + F r) / 2) *
          gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile ((1 + F r) / 2)) ≤
        r * deriv F r)
    (hs : 0 < s) (hst : s ≤ t) :
    (gaussianReal 0 1).quantile ((1 + F s) / 2) / s ≤
      (gaussianReal 0 1).quantile ((1 + F t) / 2) / t := by
  exact ((hF.mono (by rw [interior_Icc])).monotoneOn_quantile_gaussianReal_div_iff
    (convex_Icc s t) (fun r hr ↦ hs.trans_le hr.1) hFc hFrange).2
    (fun r hr ↦ h r (by simpa only [interior_Icc] using hr))
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst

/-- If `F` satisfies the strip differential inequality on `(s, t)` and `0 < s ≤ t`, then
`2 Φ((t / s) a(s)) - 1 ≤ F t`, where `a(s) = Φ⁻¹((1 + F s) / 2)`.
For mass functions, the centered strip matched at scale `s`, dilated by `t / s`, has at most
the mass of the set at scale `t`. -/
theorem two_mul_cdf_mul_quantile_gaussianReal_sub_one_le_of_le_mul_deriv
    {F : ℝ → ℝ} {s t : ℝ}
    (hF : DifferentiableOn ℝ F (Ioo s t)) (hFc : ContinuousOn F (Icc s t))
    (hFrange : ∀ r ∈ Icc s t, F r ∈ Ioo (-1) 1)
    (h : ∀ r ∈ Ioo s t,
      2 * (gaussianReal 0 1).quantile ((1 + F r) / 2) *
          gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile ((1 + F r) / 2)) ≤
        r * deriv F r)
    (hs : 0 < s) (hst : s ≤ t) :
    2 * cdf (gaussianReal 0 1)
      (t / s * (gaussianReal 0 1).quantile ((1 + F s) / 2)) - 1 ≤ F t := by
  have ht := hs.trans_le hst
  have hm := hF.quantile_gaussianReal_div_le_div_of_le_mul_deriv hFc hFrange h hs hst
  have hq : t / s * (gaussianReal 0 1).quantile ((1 + F s) / 2) ≤
      (gaussianReal 0 1).quantile ((1 + F t) / 2) := by
    rw [div_le_div_iff₀ hs ht] at hm
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith
  exact (strip_cdf_comparisons (hFrange t (right_mem_Icc.2 hst))).1 hq

/-- If `F` satisfies the strip differential inequality on `(s, t)` and `0 < s ≤ t`, then
`F s ≤ 2 Φ((s / t) a(t)) - 1`, where `a(t) = Φ⁻¹((1 + F t) / 2)`.
For mass functions, the strip matched at scale `t`, dilated by `s / t`, has at least the mass
of the set at scale `s`. Together with
`DifferentiableOn.two_mul_cdf_mul_quantile_gaussianReal_sub_one_le_of_le_mul_deriv`, this gives both
directions of strip comparison about any reference scale. -/
theorem le_two_mul_cdf_mul_quantile_gaussianReal_sub_one_of_le_mul_deriv
    {F : ℝ → ℝ} {s t : ℝ}
    (hF : DifferentiableOn ℝ F (Ioo s t)) (hFc : ContinuousOn F (Icc s t))
    (hFrange : ∀ r ∈ Icc s t, F r ∈ Ioo (-1) 1)
    (h : ∀ r ∈ Ioo s t,
      2 * (gaussianReal 0 1).quantile ((1 + F r) / 2) *
          gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile ((1 + F r) / 2)) ≤
        r * deriv F r)
    (hs : 0 < s) (hst : s ≤ t) :
    F s ≤ 2 * cdf (gaussianReal 0 1)
      (s / t * (gaussianReal 0 1).quantile ((1 + F t) / 2)) - 1 := by
  have ht := hs.trans_le hst
  have hm := hF.quantile_gaussianReal_div_le_div_of_le_mul_deriv hFc hFrange h hs hst
  have hq : (gaussianReal 0 1).quantile ((1 + F s) / 2) ≤
      s / t * (gaussianReal 0 1).quantile ((1 + F t) / 2) := by
    rw [div_le_div_iff₀ hs ht] at hm
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith
  exact (strip_cdf_comparisons (hFrange s (left_mem_Icc.2 hst))).2 hq

end DifferentiableOn

namespace TauCeti.Probability

open Filter Topology

-- Perturb the slope of a matched strip to turn equality into strict comparison.
private theorem strip_comparison_of_single_crossing {F : ℝ → ℝ} {D : Set ℝ}
    (hpos : ∀ t ∈ D, 0 < t) (hn : ∀ t ∈ D, 0 ≤ F t)
    (h : ∀ b : ℝ, 0 < b → ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      2 * cdf (gaussianReal 0 1) (s * b) - 1 < F s →
      2 * cdf (gaussianReal 0 1) (t * b) - 1 ≤ F t)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) {b : ℝ}
    (he : F s = 2 * cdf (gaussianReal 0 1) (s * b) - 1) :
    (s ≤ t → 2 * cdf (gaussianReal 0 1) (t * b) - 1 ≤ F t) ∧
    (t ≤ s → F t ≤ 2 * cdf (gaussianReal 0 1) (t * b) - 1) := by
  let G (r u : ℝ) := 2 * cdf (gaussianReal 0 1) (r * u) - 1
  have hc : Continuous (G t) :=
    ((continuous_const.mul ((lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.comp
      (continuous_const.mul continuous_id'))).sub continuous_const)
  have hm : StrictMono (G s) := by
    intro x y hxy
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left
      (strictMono_cdf_gaussianReal 0 one_ne_zero (mul_lt_mul_of_pos_left hxy (hpos s hs)))
      two_pos) 1
  have hz (r : ℝ) : G r 0 = 0 := by
    norm_num [G, cdf_gaussianReal_self 0 one_ne_zero]
  have hb : 0 ≤ b := hm.le_iff_le.mp ((hz s).trans_le ((hn s hs).trans_eq he))
  constructor
  · intro hst
    rcases hb.eq_or_lt with rfl | hb
    · exact (hz t).trans_le (hn t ht)
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio b) (x := b))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)] with u hu hu0
    exact h u hu0 s hs t ht hst ((hm hu).trans_eq he.symm)
  · intro hts
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi b) (x := b))
    filter_upwards [self_mem_nhdsWithin] with u (hu : b < u)
    exact le_of_not_gt fun hu' ↦ (hm hu).not_ge
      ((h u (hb.trans_lt hu) t ht s hs hts hu').trans_eq he)

-- Match the strip at the larger radius. A strict reversal there would force
-- a reversal at the smaller radius as well.
private theorem single_crossing_of_strip_comparison {F : ℝ → ℝ} {D : Set ℝ}
    (hpos : ∀ t ∈ D, 0 < t) (hn : ∀ t ∈ D, 0 ≤ F t)
    (h : ∀ s ∈ D, ∀ t ∈ D, ∀ b : ℝ, F s = 2 * cdf (gaussianReal 0 1) (s * b) - 1 →
      t ≤ s → F t ≤ 2 * cdf (gaussianReal 0 1) (t * b) - 1)
    {b s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s ≤ t)
    (hsmall : 2 * cdf (gaussianReal 0 1) (s * b) - 1 < F s) :
    2 * cdf (gaussianReal 0 1) (t * b) - 1 ≤ F t := by
  by_contra! hlarge
  have hlevel : (1 + F t) / 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hn t ht, cdf_gaussianReal_lt_one 0 one_ne_zero (t * b)]
  let a := (gaussianReal 0 1).quantile ((1 + F t) / 2) / t
  have ha : F t = 2 * cdf (gaussianReal 0 1) (t * a) - 1 := by
    unfold a
    rw [mul_div_cancel₀ _ (hpos t ht).ne', cdf_quantile_gaussianReal 0 one_ne_zero hlevel]
    ring
  have hab : a < b := by
    apply lt_of_mul_lt_mul_left _ (hpos t ht).le
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
    linarith
  have hlt := strictMono_cdf_gaussianReal 0 one_ne_zero
    (mul_lt_mul_of_pos_left hab (hpos s hs))
  linarith [h t ht s hs a ha hst]

/-- On any set of positive scales, a nonnegative profile crosses each Gaussian strip
profile at most once from below exactly when it lies below each matched strip before
the matching scale and above it afterwards. Equality is allowed on both sides. -/
theorem gaussianReal_single_crossing_iff_strip_comparison {F : ℝ → ℝ} {D : Set ℝ}
    (hpos : ∀ t ∈ D, 0 < t) (hn : ∀ t ∈ D, 0 ≤ F t) :
    (∀ b : ℝ, 0 < b → ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      2 * cdf (gaussianReal 0 1) (s * b) - 1 < F s →
      2 * cdf (gaussianReal 0 1) (t * b) - 1 ≤ F t) ↔
    ∀ s ∈ D, ∀ t ∈ D, ∀ b : ℝ, F s = 2 * cdf (gaussianReal 0 1) (s * b) - 1 →
      (s ≤ t → 2 * cdf (gaussianReal 0 1) (t * b) - 1 ≤ F t) ∧
      (t ≤ s → F t ≤ 2 * cdf (gaussianReal 0 1) (t * b) - 1) := by
  constructor
  · exact fun h _ hs _ ht _ he ↦ strip_comparison_of_single_crossing hpos hn h hs ht he
  · intro h b _ s hs t ht hst
    exact single_crossing_of_strip_comparison hpos hn
      (fun v hv w hw u he ↦ (h v hv w hw u he).2) hs ht hst

end TauCeti.Probability
