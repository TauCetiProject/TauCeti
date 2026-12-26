/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
import TauCeti.Analysis.Convex.Function.Basic

/-!
# Gaussian interval masses and density differences

Write `Φ = cdf (gaussianReal 0 1)` and `φ = gaussianPDFReal 0 1`. For nonempty
intervals, the density-difference-to-mass ratio increases when both endpoints increase.
If the first interval has positive midpoint, the ratio
`(Φ(d) - Φ(c)) / (φ(c) - φ(d))` decreases when both endpoints increase.
A half-line version compares `φ(c) - φ(d)` with the
mass `Φ(d) - Φ(c)` and the tail beyond any `s ≥ c`.

These comparisons supply scalar bounds for planar Gaussian width–perimeter estimates.
In particular, `gaussianPDFReal_le_add_mul_of_one_sub_cdf_le` converts a weighted
inequality between Gaussian tail probabilities into the corresponding density inequality.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemmas 7 and 8.
-/

public section

open Set ProbabilityTheory

namespace TauCeti.Probability

/-- The ratio of endpoint-density difference to Gaussian interval mass increases
when both endpoints increase. There is no sign restriction on the endpoints, and
the intervals may overlap. -/
theorem gaussianPDFReal_sub_div_cdf_sub_le {c₁ d₁ c₂ d₂ : ℝ}
    (h₁ : c₁ < d₁) (h₂ : c₂ < d₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    (gaussianPDFReal 0 1 c₁ - gaussianPDFReal 0 1 d₁) /
        (cdf (gaussianReal 0 1) d₁ - cdf (gaussianReal 0 1) c₁) ≤
      (gaussianPDFReal 0 1 c₂ - gaussianPDFReal 0 1 d₂) /
        (cdf (gaussianReal 0 1) d₂ - cdf (gaussianReal 0 1) c₂) := by
  have hm := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have hconv := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.neg
  have h := hconv.slope_le_slope
    ⟨cdf_nonneg _ c₁, cdf_le_one _ c₁⟩ ⟨cdf_nonneg _ d₂, cdf_le_one _ d₂⟩
    (hm h₁) (hm h₂) (hm.monotone hc) (hm.monotone hd)
  simpa only [slope_def_field, Pi.neg_apply, neg_sub_neg,
    gaussianIsoperimetricProfile_cdf] using h

/-- **Gaussian interval ratio comparison.** The ratio of Gaussian interval mass to
the difference of its endpoint densities decreases when both endpoints increase,
provided the first interval has positive midpoint. The intervals may overlap. The second
pair of endpoints need not be ordered, since the ratio is symmetric in them. -/
theorem cdf_sub_div_gaussianPDFReal_sub_le {c₁ d₁ c₂ d₂ : ℝ}
    (hc₁ : 0 < c₁ + d₁) (h₁ : c₁ < d₁) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    (cdf (gaussianReal 0 1) d₂ - cdf (gaussianReal 0 1) c₂) /
        (gaussianPDFReal 0 1 c₂ - gaussianPDFReal 0 1 d₂) ≤
      (cdf (gaussianReal 0 1) d₁ - cdf (gaussianReal 0 1) c₁) /
        (gaussianPDFReal 0 1 c₁ - gaussianPDFReal 0 1 d₁) := by
  have hm := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have hpos {c d : ℝ} (hmid : 0 < c + d) (hcd : c < d) :
      0 < gaussianPDFReal 0 1 c - gaussianPDFReal 0 1 d := by
    have hsq : c ^ 2 < d ^ 2 := by nlinarith [mul_pos (sub_pos.2 hcd) hmid]
    rw [sub_pos, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
    gcongr
  have key {c d : ℝ} (hcd : c < d) (hc : c₁ ≤ c) (hd : d₁ ≤ d) :
      (cdf (gaussianReal 0 1) d - cdf (gaussianReal 0 1) c) /
          (gaussianPDFReal 0 1 c - gaussianPDFReal 0 1 d) ≤
        (cdf (gaussianReal 0 1) d₁ - cdf (gaussianReal 0 1) c₁) /
          (gaussianPDFReal 0 1 c₁ - gaussianPDFReal 0 1 d₁) := by
    have h := gaussianPDFReal_sub_div_cdf_sub_le h₁ hcd hc hd
    exact (div_le_div_iff₀ (hpos (by linarith) hcd) (hpos hc₁ h₁)).2
      (by simpa only [mul_comm] using
        (div_le_div_iff₀ (sub_pos.2 (hm h₁)) (sub_pos.2 (hm hcd))).1 h)
  rcases lt_trichotomy c₂ d₂ with h₂ | rfl | h₂
  · exact key h₂ hc hd
  · simpa using (div_pos (sub_pos.2 (hm h₁)) (hpos hc₁ h₁)).le
  · -- Exchanging `c₂` and `d₂` negates both the numerator and the denominator.
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact key h₂ (h₁.le.trans hd) (hd.trans h₂.le)

/-- **Gaussian interval-to-tail comparison.** The density difference on `(c, d)` is
controlled by its mass and the density-to-tail ratio at any `s ≥ c`. There is no
sign restriction on the endpoints. This includes the infinite upper endpoint in
the interval ratio comparison without introducing values at infinity. -/
theorem one_sub_cdf_mul_gaussianPDFReal_sub_le {c d s : ℝ}
    (hcd : c ≤ d) (hcs : c ≤ s) :
    (1 - cdf (gaussianReal 0 1) s) *
        (gaussianPDFReal 0 1 c - gaussianPDFReal 0 1 d) ≤
      (cdf (gaussianReal 0 1) d - cdf (gaussianReal 0 1) c) *
        gaussianPDFReal 0 1 s := by
  rcases hcd.eq_or_lt with rfl | hcd
  · simp
  have hm := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have hconv := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.neg
  have h := hconv.slope_le_slope
    ⟨cdf_nonneg _ c, cdf_le_one _ c⟩ ⟨zero_le_one, le_rfl⟩
    (hm hcd) (cdf_gaussianReal_lt_one 0 one_ne_zero s) (hm.monotone hcs) (cdf_le_one _ _)
  simp only [slope_def_field, Pi.neg_apply, neg_sub_neg, gaussianIsoperimetricProfile_cdf,
    gaussianIsoperimetricProfile_one, sub_zero] at h
  have htail : 0 < 1 - cdf (gaussianReal 0 1) s :=
    sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero s)
  simpa only [mul_comm] using
    (div_le_div_iff₀ (sub_pos.2 (hm hcd)) htail).1 h

/-- **Tail-to-density comparison.** For `p ≥ 0` and `s ≥ u`, a bound
`1 - Φ(u) ≤ 1 - Φ(p) + K (1 - Φ(s))` implies `φ(u) ≤ φ(p) + K φ(s)`.
The weight `K` can be any nonnegative real number. -/
theorem gaussianPDFReal_le_add_mul_of_one_sub_cdf_le {u p s K : ℝ}
    (hp : 0 ≤ p) (hus : u ≤ s) (hK : 0 ≤ K)
    (h : 1 - cdf (gaussianReal 0 1) u ≤ 1 - cdf (gaussianReal 0 1) p +
      K * (1 - cdf (gaussianReal 0 1) s)) :
    gaussianPDFReal 0 1 u ≤ gaussianPDFReal 0 1 p + K * gaussianPDFReal 0 1 s := by
  rcases le_or_gt p u with hpu | hup
  · exact (antitoneOn_gaussianPDFReal 0 1 hp (hp.trans hpu) hpu).trans
      (le_add_of_nonneg_right (mul_nonneg hK (gaussianPDFReal_nonneg _ _ _)))
  · have hcomp := one_sub_cdf_mul_gaussianPDFReal_sub_le hup.le hus
    have hmass : cdf (gaussianReal 0 1) p - cdf (gaussianReal 0 1) u ≤
        K * (1 - cdf (gaussianReal 0 1) s) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hmass (gaussianPDFReal_nonneg 0 1 s)
    have htail : 0 < 1 - cdf (gaussianReal 0 1) s :=
      sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero s)
    nlinarith

end TauCeti.Probability
