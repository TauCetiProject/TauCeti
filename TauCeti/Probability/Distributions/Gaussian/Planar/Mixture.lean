/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import TauCeti.Probability.Distributions.Gaussian.MillsRatio

/-!
# From Gaussian mass mixtures to planar boundary bounds

Write `Φ` and `φ` for the standard normal distribution function and density. A bound
`Φ(a) ≤ p Φ(w) + (1 - p) Φ(x)` with `a ≥ 0` can be combined with a scalar
exponential comparison to bound `w²` from below. This converts estimates for exponential
mixtures into estimates for planar Gaussian boundaries.

The radius comparison `sq_add_le_sq_of_cdf_mixture_of_exp_le` allows arbitrary weights
`0 < p ≤ 1`. For `p = Φ(y)`, taking the candidate squared displacement to be
`(millsRatio y * (a² - x²))²` gives the boundary estimate
`add_mul_gaussianPDFReal_le_of_cdf_mixture_of_exp_le`, uniformly in the tangent slope.
The exponential comparison remains an explicit scalar hypothesis.

The argument uses concavity of the Gaussian isoperimetric profile to compare the
density at the mixture quantile with the mixture of the endpoint densities. Thus it
also covers zero radii and coincident radii without dividing by a radius.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemma 12. The density comparison here uses
  concavity of the Gaussian isoperimetric profile in place of its interval estimates.
-/

public section

open Set Real ProbabilityTheory

namespace TauCeti.Probability

/-- A Gaussian mass-mixture bound and an exponential-mixture comparison give a lower
bound for the squared outer radius. The candidate squared displacement `c` may be any
real number; the weight must be positive, and weight one is allowed. -/
theorem sq_add_le_sq_of_cdf_mixture_of_exp_le {x a w p c : ℝ}
    (ha : 0 ≤ a) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hmass : cdf (gaussianReal 0 1) a ≤
      p * cdf (gaussianReal 0 1) w + (1 - p) * cdf (gaussianReal 0 1) x)
    (hexp : exp (-(a ^ 2 - x ^ 2) / 2) ≤ p * exp (-c / 2) + 1 - p) :
    x ^ 2 + c ≤ w ^ 2 := by
  let u := p * cdf (gaussianReal 0 1) w + (1 - p) * cdf (gaussianReal 0 1) x
  have hp₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hu : u ∈ Ioo 0 1 := by
    constructor
    · dsimp only [u]
      exact add_pos_of_pos_of_nonneg (mul_pos hp (cdf_gaussianReal_pos 0 one_ne_zero w))
        (mul_nonneg hp₀ (cdf_nonneg _ _))
    · dsimp only [u]
      nlinarith [cdf_gaussianReal_lt_one 0 one_ne_zero w,
        cdf_gaussianReal_lt_one 0 one_ne_zero x,
        mul_nonneg (sub_nonneg.mpr hp₁) (sub_pos.mpr
          (cdf_gaussianReal_lt_one 0 one_ne_zero x)).le]
  have hq := cdf_quantile_gaussianReal 0 one_ne_zero hu
  have haq : a ≤ (gaussianReal 0 1).quantile u := by
    apply (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
    rwa [hq]
  have hdensity := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.2
    (show cdf (gaussianReal 0 1) w ∈ Icc 0 1 from ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (show cdf (gaussianReal 0 1) x ∈ Icc 0 1 from ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    hp.le (sub_nonneg.mpr hp₁) (by ring : p + (1 - p) = 1)
  simp only [smul_eq_mul, gaussianIsoperimetricProfile_cdf] at hdensity
  rw [gaussianIsoperimetricProfile_of_mem_Ioo hu] at hdensity
  have hφ := hdensity.trans (antitoneOn_gaussianPDFReal 0 1 ha (ha.trans haq) haq)
  simp only [gaussianPDFReal_zero_one, ← neg_div] at hφ
  have hnorm : 0 < (√(2 * π))⁻¹ := by positivity
  have he : p * exp (-(w ^ 2) / 2) + (1 - p) * exp (-(x ^ 2) / 2) ≤
      exp (-(a ^ 2) / 2) := by nlinarith
  have hscale : exp (-(a ^ 2) / 2) ≤
      (p * exp (-c / 2) + 1 - p) * exp (-(x ^ 2) / 2) := by
    convert mul_le_mul_of_nonneg_right hexp (exp_pos (-(x ^ 2) / 2)).le using 1
    rw [← exp_add]
    congr 1
    ring
  have hexp' : exp (-(w ^ 2) / 2) ≤ exp (-c / 2) * exp (-(x ^ 2) / 2) := by
    nlinarith [he.trans hscale]
  rw [← exp_add, exp_le_exp] at hexp'
  linarith

/-- **Planar Gaussian boundary bound from scalar exponential comparison.** A mass-mixture
bound, together with the exponential comparison at the squared radial gap, controls every
tangent slope `k`. No sign restriction on `k` or ordering of the radii is required. -/
theorem add_mul_gaussianPDFReal_le_of_cdf_mixture_of_exp_le {x a w y : ℝ}
    (ha : 0 ≤ a)
    (hmass : cdf (gaussianReal 0 1) a ≤
      cdf (gaussianReal 0 1) y * cdf (gaussianReal 0 1) w +
        (1 - cdf (gaussianReal 0 1) y) * cdf (gaussianReal 0 1) x)
    (hexp : exp (-(a ^ 2 - x ^ 2) / 2) ≤
      cdf (gaussianReal 0 1) y *
        exp (-((millsRatio y * (a ^ 2 - x ^ 2)) ^ 2) / 2) +
          1 - cdf (gaussianReal 0 1) y) (k : ℝ) :
    (a ^ 2 - x ^ 2) * (1 - cdf (gaussianReal 0 1) y) +
        k * x * gaussianPDFReal 0 1 y ≤
      w * √(1 + k ^ 2) * gaussianPDFReal 0 1 y := by
  have hp := cdf_gaussianReal_pos 0 one_ne_zero y
  have hp₁ := cdf_le_one (gaussianReal 0 1) y
  have hgap : x ^ 2 ≤ a ^ 2 := by
    have he : exp (-((millsRatio y * (a ^ 2 - x ^ 2)) ^ 2) / 2) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [sq_nonneg (millsRatio y * (a ^ 2 - x ^ 2))])
    have h : exp (-(a ^ 2 - x ^ 2) / 2) ≤ 1 := hexp.trans (by nlinarith)
    rw [exp_le_one_iff] at h
    linarith
  have haw : a ≤ w := by
    by_contra h
    have hΦw := strictMono_cdf_gaussianReal 0 one_ne_zero (lt_of_not_ge h)
    have hΦx := monotone_cdf (gaussianReal 0 1) (le_of_sq_le_sq hgap ha)
    nlinarith [mul_pos hp (sub_pos.mpr hΦw),
      mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hΦx)]
  have hradius := sq_add_le_sq_of_cdf_mixture_of_exp_le ha
    hp hp₁ hmass hexp
  have hsqrt : 0 ≤ √(1 + k ^ 2) := sqrt_nonneg _
  have hsqrt_sq : √(1 + k ^ 2) ^ 2 = 1 + k ^ 2 := sq_sqrt (by positivity)
  have hbound : millsRatio y * (a ^ 2 - x ^ 2) + k * x ≤ w * √(1 + k ^ 2) := by
    apply le_of_sq_le_sq _ (mul_nonneg (ha.trans haw) hsqrt)
    rw [mul_pow, hsqrt_sq]
    nlinarith [sq_nonneg (k * (millsRatio y * (a ^ 2 - x ^ 2)) - x),
      mul_nonneg (sub_nonneg.mpr hradius) (sq_nonneg k)]
  have h := mul_le_mul_of_nonneg_right hbound (gaussianPDFReal_nonneg 0 1 y)
  rw [← millsRatio_mul_gaussianPDFReal y]
  nlinarith

end TauCeti.Probability
