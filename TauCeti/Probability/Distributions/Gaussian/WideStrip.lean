/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import TauCeti.Probability.Distributions.Gaussian.Planar.HalfTail
import TauCeti.Probability.Distributions.Gaussian.TailRadius

/-!
# Comparing Gaussian strip dilation with half-space enlargement

Write `Φ` and `φ` for the standard normal distribution function and density. A centered
strip of half-width `a > 0` has the mass of a half-space with threshold
`q = Φ⁻¹(2 Φ(a) - 1)`. The threshold is strictly concave in the half-width. Consequently
the condition `2 a φ(a) ≤ w φ(q)` on the initial rates is necessary and sufficient for
enlarging the half-space by `(t - 1) w` to give strictly more mass than dilating the strip
by `t`, for every `t > 1`.

In the wide case `w² ≥ a² + log 4`, the rate comparison is strict. Thus for a convex
body of the same mass and centered inradius `w`, the Gaussian isoperimetric lower bound
on its perimeter suffices for the inradius-weighted strip inequality. At finite scales,
the enlargement of the body by `(t - 1) w` fits inside its dilate by `t`.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemma 13 and Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace TauCeti.Probability

private theorem stripMass_mem_Ioo {a : ℝ} (ha : 0 < a) :
    2 * cdf (gaussianReal 0 1) a - 1 ∈ Ioo (0 : ℝ) 1 := by
  have h := strictMono_cdf_gaussianReal 0 one_ne_zero ha
  rw [cdf_gaussianReal_self 0 one_ne_zero] at h
  constructor <;> linarith [cdf_gaussianReal_lt_one 0 one_ne_zero a]

/-- The derivative of the half-space threshold with respect to the half-width of the
equal-mass centered strip is the ratio of their Gaussian perimeters. -/
theorem hasDerivAt_quantile_two_mul_cdf_sub_one {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x ↦ (gaussianReal 0 1).quantile (2 * cdf (gaussianReal 0 1) x - 1))
      (2 * gaussianPDFReal 0 1 a /
      gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (2 * cdf (gaussianReal 0 1) a - 1))) a := by
  rw [← inv_mul_eq_div]
  exact (hasDerivAt_quantile_gaussianReal 0 1 (stripMass_mem_Ioo ha)).comp a
    (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero a).const_mul 2).sub_const 1)

/-- The half-space threshold matching the mass of a centered Gaussian strip is strictly
concave as a function of its positive half-width. -/
theorem strictConcaveOn_quantile_two_mul_cdf_sub_one :
    StrictConcaveOn ℝ (Ioi 0)
      (fun a ↦ (gaussianReal 0 1).quantile (2 * cdf (gaussianReal 0 1) a - 1)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_quantile_two_mul_cdf_sub_one hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro a ha b hb hab
  let q (x : ℝ) := (gaussianReal 0 1).quantile (2 * cdf (gaussianReal 0 1) x - 1)
  have he (x : ℝ) (hx : 0 < x) : cdf (gaussianReal 0 1) (q x) =
      2 * cdf (gaussianReal 0 1) x - 1 :=
    cdf_quantile_gaussianReal 0 one_ne_zero (stripMass_mem_Ioo hx)
  have hq : q a < q b := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp (by
    rw [he a ha, he b hb]
    linarith [strictMono_cdf_gaussianReal 0 one_ne_zero hab])
  have hgap := sq_sub_sq_lt_sq_sub_sq_of_one_sub_cdf_gaussianReal_eq_mul
    (p₁ := a) (p₂ := b) (c := 1 / 2) (by norm_num) hq
    (by rw [he a ha]; ring) (by rw [he b hb]; ring)
  rw [(hasDerivAt_quantile_two_mul_cdf_sub_one ha).deriv,
    (hasDerivAt_quantile_two_mul_cdf_sub_one hb).deriv]
  simp only [mul_div_assoc (2 : ℝ), gaussianPDFReal_zero_one,
    mul_div_mul_left _ _ (by positivity : (√(2 * π))⁻¹ ≠ 0), ← exp_sub]
  dsimp only [q] at hgap
  refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) zero_lt_two
  linarith

/-- For a centered strip of half-width `a` and an equal-mass half-space with threshold `q`,
enlarging the half-space by `(t - 1) w` gives more mass than dilating the strip by `t` at every
scale `t > 1` exactly when the initial rate of enlargement is at least that of dilation.
Equality of the rates still gives strict comparison at every such scale. -/
theorem forall_two_mul_cdf_mul_sub_one_lt_cdf_add_iff {a q w : ℝ}
    (hq : cdf (gaussianReal 0 1) q = 2 * cdf (gaussianReal 0 1) a - 1) :
    (∀ t : ℝ, 1 < t → 2 * cdf (gaussianReal 0 1) (t * a) - 1 <
      cdf (gaussianReal 0 1) (q + (t - 1) * w)) ↔
      2 * a * gaussianPDFReal 0 1 a ≤ w * gaussianPDFReal 0 1 q := by
  have ha : 0 < a := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp (by
    rw [cdf_gaussianReal_self 0 one_ne_zero]
    linarith [cdf_gaussianReal_pos 0 one_ne_zero q])
  let Q (x : ℝ) := (gaussianReal 0 1).quantile (2 * cdf (gaussianReal 0 1) x - 1)
  have he : Q a = q := by
    unfold Q
    rw [← hq, quantile_cdf_gaussianReal 0 one_ne_zero]
  have hφ := gaussianPDFReal_pos 0 1 q one_ne_zero
  have hs (t : ℝ) (ht : 1 < t) :
      2 * cdf (gaussianReal 0 1) (t * a) - 1 < cdf (gaussianReal 0 1) (q + (t - 1) * w) ↔
        slope Q a (t * a) < w / a := by
    have hta : a < t * a := lt_mul_of_one_lt_left ha ht
    rw [← cdf_quantile_gaussianReal 0 one_ne_zero (stripMass_mem_Ioo (ha.trans hta)),
      (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt, slope_def_field, he,
      div_lt_div_iff₀ (sub_pos.mpr hta) ha]
    unfold Q
    rw [show t * a - a = (t - 1) * a by ring, ← mul_assoc, mul_lt_mul_iff_left₀ ha]
    rw [sub_lt_iff_lt_add, mul_comm w, add_comm _ q]
  rw [← div_le_iff₀ hφ, mul_right_comm 2 a, mul_div_right_comm, ← le_div_iff₀ ha]
  have hdq : HasDerivAt Q (2 * gaussianPDFReal 0 1 a / gaussianPDFReal 0 1 q) a := by
    rw [← he]
    exact hasDerivAt_quantile_two_mul_cdf_sub_one ha
  constructor
  · intro h
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdq).2
    filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
    have ht := (one_lt_div ha).mpr hb
    simpa only [div_mul_cancel₀ _ ha.ne'] using ((hs _ ht).mp (h _ ht)).le
  · intro h t ht
    have hta : a < t * a := lt_mul_of_one_lt_left ha ht
    exact (hs t ht).mpr ((strictConcaveOn_quantile_two_mul_cdf_sub_one.slope_lt_of_hasDerivAt
      ha (ha.trans hta) hta hdq).trans_le h)

/-- **Wide-strip comparison.** At the mass of a centered strip of positive half-width `a`,
the Gaussian isoperimetric profile multiplied by `w ≥ √(a² + log 4)` strictly exceeds
the strip's Gaussian perimeter multiplied by `a`. -/
theorem two_mul_mul_gaussianPDFReal_lt_mul_gaussianIsoperimetricProfile {a w : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (hwide : a ^ 2 + log 4 ≤ w ^ 2) :
    2 * a * gaussianPDFReal 0 1 a <
      w * gaussianIsoperimetricProfile (2 * cdf (gaussianReal 0 1) a - 1) := by
  let q := (gaussianReal 0 1).quantile (2 * cdf (gaussianReal 0 1) a - 1)
  have hq : cdf (gaussianReal 0 1) q = 2 * cdf (gaussianReal 0 1) a - 1 :=
    cdf_quantile_gaussianReal 0 one_ne_zero (stripMass_mem_Ioo ha)
  have hgap := sq_mul_four_mul_exp_sub_one_lt_log_four_of_half_tail
    (p := a) (q := q) (by linarith)
  rw [← hq, gaussianIsoperimetricProfile_cdf]
  have hφ := gaussianPDFReal_pos 0 1 q one_ne_zero
  rw [← div_lt_iff₀ hφ, mul_div_assoc]
  simp only [gaussianPDFReal_zero_one, mul_div_mul_left _ _ (by positivity : (√(2 * π))⁻¹ ≠ 0),
    ← exp_sub]
  refine (sq_lt_sq₀ (by positivity) hw).mp ?_
  rw [mul_pow, ← exp_natCast_mul]
  have he : (↑(2 : ℕ) : ℝ) * (-(a ^ 2 / 2) - -(q ^ 2 / 2)) = q ^ 2 - a ^ 2 := by ring
  rw [he]
  linarith

end TauCeti.Probability
