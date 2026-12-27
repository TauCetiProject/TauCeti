/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The median and mean of a truncated Gaussian

For the standard Gaussian conditioned to lie above a threshold `q`, its median `p`
satisfies `p ≤ gaussianHazard q`, the conditional mean. Equivalently,
`p * millsRatio q ≤ 1`. This bounds the median using the original threshold alone,
without approximating the Gaussian quantile numerically.

The estimate supplies the squared-Mills-ratio bound in Latała and Oleszkiewicz's Gaussian
half-tail comparison. The argument integrates the tangent gap
`Φ(x) - Φ(p) - φ(p) (x - p)` against the density, using an explicit primitive. Since
`p ≥ 0`, the gap is nonpositive on `[0, ∞)` by concavity of `Φ` there, and once
nonpositive it stays nonpositive. If the gap is nonpositive at `q`, the primitive decreases
on `[q, ∞)` and is compared with its limit at `+∞`; otherwise it increases on `(-∞, q]` and
is compared with its limit at `-∞`.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, proof of Lemma 13, Case 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace TauCeti.Probability

private theorem hasDerivAt_cdf_tangent_primitive (p x : ℝ) : HasDerivAt
    (fun x ↦ (cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) p) ^ 2 +
      2 * gaussianPDFReal 0 1 p * (gaussianPDFReal 0 1 x + p * cdf (gaussianReal 0 1) x))
    (2 * gaussianPDFReal 0 1 x * (cdf (gaussianReal 0 1) x -
      cdf (gaussianReal 0 1) p - gaussianPDFReal 0 1 p * (x - p))) x := by
  convert (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub_const _).pow 2).add
    (((hasDerivAt_gaussianPDFReal 0 1 x).add
      ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_mul p)).const_mul
        (2 * gaussianPDFReal 0 1 p)) using 1
  simp only [sub_zero, NNReal.coe_one, div_one]
  ring

/-- For `p ≥ 0`, the tangent gap of the standard Gaussian CDF at `p` stays nonpositive
once it is nonpositive. -/
private theorem cdf_tangent_gap_nonpos_of_le {p y z : ℝ} (hp : 0 ≤ p) (hyz : y ≤ z)
    (hy : cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) p -
      gaussianPDFReal 0 1 p * (y - p) ≤ 0) :
    cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) p -
      gaussianPDFReal 0 1 p * (z - p) ≤ 0 := by
  have hconc (x : ℝ) (hx : 0 ≤ x) : cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) p -
      gaussianPDFReal 0 1 p * (x - p) ≤ 0 := by
    rcases le_total p x with hpx | hxp
    · have := cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal 0 1 hp hpx
      nlinarith
    · have := sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub 0 1 hx hxp
      nlinarith
  rcases le_total 0 z with hz | hz
  · exact hconc z hz
  rcases le_total (-p) z with hpz | hzp
  · have h0 := hconc 0 le_rfl
    have hm := sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub 0 1 le_rfl (neg_nonneg.2 hz)
    have hφ := antitoneOn_gaussianPDFReal 0 1 (neg_nonneg.2 hz) hp (by linarith)
    rw [gaussianPDFReal_zero_neg, cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_self 0 one_ne_zero] at hm
    rw [gaussianPDFReal_zero_neg] at hφ
    rw [cdf_gaussianReal_self 0 one_ne_zero] at h0
    nlinarith [mul_nonneg (neg_nonneg.2 hz) (sub_nonneg.2 hφ)]
  · have hm := cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal 0 1
      (a := -z) (b := -y) (by linarith) (by linarith)
    have hφ := antitoneOn_gaussianPDFReal 0 1 hp (by linarith : (0 : ℝ) ≤ -z) (by linarith)
    rw [cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg,
      gaussianPDFReal_zero_neg] at hm
    rw [gaussianPDFReal_zero_neg] at hφ
    nlinarith [mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 hφ)]

/-- For `p ≥ 0`, the explicit primitive of the density-weighted tangent gap at `p` is
bounded below at every `q` by its limit at `+∞`. -/
private theorem le_cdf_tangent_primitive {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    (1 - cdf (gaussianReal 0 1) p) ^ 2 + 2 * gaussianPDFReal 0 1 p * p ≤
      (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) p) ^ 2 + 2 * gaussianPDFReal 0 1 p *
        (gaussianPDFReal 0 1 q + p * cdf (gaussianReal 0 1) q) := by
  have hd := hasDerivAt_cdf_tangent_primitive p
  have hφ := tendsto_gaussianPDFReal_cocompact 0 1
  by_cases hg : cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) p -
      gaussianPDFReal 0 1 p * (q - p) ≤ 0
  · have hΦ := tendsto_cdf_atTop (gaussianReal 0 1)
    have hlim := ((hΦ.sub_const (cdf (gaussianReal 0 1) p)).pow 2).add
      (((hφ.mono_left atTop_le_cocompact).add (hΦ.const_mul p)).const_mul
        (2 * gaussianPDFReal 0 1 p))
    have := le_of_tendsto_atTop_of_hasDerivAt_nonpos (x := q)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ hd y) hlim
      fun y hy ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 y))
        (cdf_tangent_gap_nonpos_of_le hp hy.le hg)
    simpa only [mul_one, zero_add] using this
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic q)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ (hd y).hasDerivWithinAt)
      fun y hy ↦ mul_nonneg (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 y)) <|
        le_of_not_ge fun h ↦ hg (cdf_tangent_gap_nonpos_of_le hp (interior_subset hy) h)
    have hΦ := tendsto_cdf_atBot (gaussianReal 0 1)
    have hlim := ((hΦ.sub_const (cdf (gaussianReal 0 1) p)).pow 2).add
      (((hφ.mono_left atBot_le_cocompact).add (hΦ.const_mul p)).const_mul
        (2 * gaussianPDFReal 0 1 p))
    have h1 := le_of_tendsto hlim
      (eventually_atBot.2 ⟨q, fun y hy ↦ hmono hy (mem_Iic.2 le_rfl) hy⟩)
    have hm := sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub 0 1 le_rfl hp
    rw [cdf_gaussianReal_self 0 one_ne_zero] at hm
    simp only [mul_zero, add_zero, zero_sub, neg_sq] at h1
    nlinarith

/-- The median of a standard Gaussian conditioned to exceed `q` is at most its
conditional mean, the Gaussian hazard rate at `q`. The half-tail equation determines
the median, so no separate positivity or ordering assumption on `p` is needed. -/
theorem le_gaussianHazard_of_two_mul_one_sub_cdf_eq {p q : ℝ}
    (hT : 2 * (1 - cdf (gaussianReal 0 1) p) = 1 - cdf (gaussianReal 0 1) q) :
    p ≤ gaussianHazard q := by
  have hqT := cdf_gaussianReal_lt_one 0 one_ne_zero q
  have hp : 0 < p := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 (by
    rw [cdf_gaussianReal_self 0 one_ne_zero]
    linarith [cdf_gaussianReal_pos 0 one_ne_zero q])
  have h := le_cdf_tangent_primitive hp.le q
  have hs : (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) p) ^ 2 =
      (1 - cdf (gaussianReal 0 1) p) ^ 2 := by
    have : cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) p =
        -(1 - cdf (gaussianReal 0 1) p) := by linarith
    rw [this, neg_sq]
  rw [hs] at h
  have hmean : p * (1 - cdf (gaussianReal 0 1) q) ≤ gaussianPDFReal 0 1 q := by
    have hφp := gaussianPDFReal_pos 0 1 p one_ne_zero
    nlinarith
  rw [gaussianHazard_def, le_div_iff₀ (by linarith)]
  exact hmean

end TauCeti.Probability
