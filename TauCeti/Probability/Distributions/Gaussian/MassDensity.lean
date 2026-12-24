/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile

/-!
# Gaussian interval masses and density differences

Write `Φ = cdf (gaussianReal 0 1)` and `φ = gaussianPDFReal 0 1`. For nonempty
intervals in `[0, ∞)`, the ratio `(Φ(d) - Φ(c)) / (φ(c) - φ(d))` decreases when
both endpoints increase. A half-line version compares `φ(c) - φ(d)` with the
mass `Φ(d) - Φ(c)` and the tail beyond any `s ≥ c`.

These comparisons convert inequalities between Gaussian tail probabilities into
inequalities between densities. They are used in planar Gaussian width–perimeter
estimates. Concavity of the Gaussian isoperimetric profile supplies both the finite
and half-line comparisons, including intervals starting at zero.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemmas 7 and 8.
-/

public section

open Set ProbabilityTheory

namespace TauCeti.Probability

/-- The negative secant slopes of the Gaussian profile increase when both endpoints
increase. Probability levels zero and one are allowed. -/
private theorem profile_sub_div_sub_le {a b c d : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1)
    (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hbd : b ≤ d) :
    (gaussianIsoperimetricProfile a - gaussianIsoperimetricProfile b) / (b - a) ≤
      (gaussianIsoperimetricProfile c - gaussianIsoperimetricProfile d) / (d - c) := by
  have hconv := strictConcaveOn_gaussianIsoperimetricProfile.concaveOn.neg
  have had : a < d := hab.trans_le hbd
  have h₁ := hconv.monotoneOn_slope_gt ha ⟨hb, hab⟩ ⟨hd, had⟩ hbd
  have h₂ := hconv.monotoneOn_slope_lt hd ⟨ha, had⟩ ⟨hc, hcd⟩ hac
  rw [slope_comm _ d a, slope_comm _ d c] at h₂
  simpa only [slope_def_field, Pi.neg_apply, neg_sub_neg] using h₁.trans h₂

/-- **Gaussian interval ratio comparison.** On the nonnegative half-line, the ratio of
an interval's Gaussian mass to the difference of its endpoint densities decreases
when both endpoints increase. The intervals may overlap. -/
theorem cdf_sub_div_gaussianPDFReal_sub_le {c₁ d₁ c₂ d₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (h₁ : c₁ < d₁) (h₂ : c₂ < d₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    (cdf (gaussianReal 0 1) d₂ - cdf (gaussianReal 0 1) c₂) /
        (gaussianPDFReal 0 1 c₂ - gaussianPDFReal 0 1 d₂) ≤
      (cdf (gaussianReal 0 1) d₁ - cdf (gaussianReal 0 1) c₁) /
        (gaussianPDFReal 0 1 c₁ - gaussianPDFReal 0 1 d₁) := by
  have hm := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have hmem (x : ℝ) : cdf (gaussianReal 0 1) x ∈ Icc 0 1 :=
    ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have h := profile_sub_div_sub_le (hmem c₁) (hmem d₁) (hmem c₂) (hmem d₂)
    (hm h₁) (hm h₂) (hm.monotone hc) (hm.monotone hd)
  simp only [gaussianIsoperimetricProfile_cdf] at h
  have hpos {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
      0 < gaussianPDFReal 0 1 c - gaussianPDFReal 0 1 d := by
    rw [sub_pos, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
    gcongr
  exact (div_le_div_iff₀ (hpos (hc₁.trans hc) h₂) (hpos hc₁ h₁)).2
    (by simpa only [mul_comm] using
      (div_le_div_iff₀ (sub_pos.2 (hm h₁)) (sub_pos.2 (hm h₂))).1 h)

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
  have hmem (x : ℝ) : cdf (gaussianReal 0 1) x ∈ Icc 0 1 :=
    ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  have h := profile_sub_div_sub_le (hmem c) (hmem d) (hmem s) ⟨zero_le_one, le_rfl⟩
    (hm hcd) (cdf_gaussianReal_lt_one 0 one_ne_zero s) (hm.monotone hcs) (cdf_le_one _ _)
  simp only [gaussianIsoperimetricProfile_cdf, gaussianIsoperimetricProfile_one,
    sub_zero] at h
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
