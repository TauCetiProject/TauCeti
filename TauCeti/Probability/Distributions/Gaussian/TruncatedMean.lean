/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio

/-!
# The median and mean of a positive truncated Gaussian

For the standard Gaussian conditioned to lie above a nonnegative threshold `q`, its
median `p` satisfies `p ≤ gaussianHazard q`, the conditional mean. Equivalently,
`p * millsRatio q ≤ 1`. This bounds the median using the original threshold alone,
without approximating the Gaussian quantile numerically.

The estimate supplies the squared-Mills-ratio bound in the positive-threshold case of
Latała and Oleszkiewicz's Gaussian half-tail comparison. The argument integrates the
tangent bound for the concave Gaussian CDF on the positive half-line, using an explicit
primitive and its limit at infinity.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, proof of Lemma 13, Case 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace TauCeti.Probability

private theorem antitoneOn_cdf_tangent_primitive {p : ℝ} (hp : 0 ≤ p) :
    AntitoneOn (fun x ↦ (cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) p) ^ 2 +
      2 * gaussianPDFReal 0 1 p * (gaussianPDFReal 0 1 x + p * cdf (gaussianReal 0 1) x))
      (Ici 0) := by
  have hd (x : ℝ) : HasDerivAt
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
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).hasDerivWithinAt) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := interior_subset hx
  apply mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 x))
  rcases le_total p x with hpx | hxp
  · have := cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal 0 1 hp hpx
    nlinarith
  · have := sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub 0 1 hx0 hxp
    nlinarith

/-- The median of a standard Gaussian conditioned to exceed `q ≥ 0` is at most its
conditional mean, the Gaussian hazard rate at `q`. The half-tail equation determines
the median, so no separate positivity or ordering assumption on `p` is needed. -/
theorem le_gaussianHazard_of_two_mul_one_sub_cdf_eq {p q : ℝ} (hq : 0 ≤ q)
    (hT : 2 * (1 - cdf (gaussianReal 0 1) p) = 1 - cdf (gaussianReal 0 1) q) :
    p ≤ gaussianHazard q := by
  have hqT := cdf_gaussianReal_lt_one 0 one_ne_zero q
  have hqp : q < p := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 (by linarith)
  have hm := antitoneOn_cdf_tangent_primitive (hq.trans hqp.le)
  have hΦ := tendsto_cdf_atTop (gaussianReal 0 1)
  have hφ := (tendsto_gaussianPDFReal_cocompact 0 1).mono_left
    (show (atTop : Filter ℝ) ≤ cocompact ℝ from atTop_le_cocompact)
  have hlim := ((hΦ.sub_const (cdf (gaussianReal 0 1) p)).pow 2).add
    ((hφ.add (hΦ.const_mul p)).const_mul (2 * gaussianPDFReal 0 1 p))
  have h := le_of_tendsto hlim (eventually_atTop.2 ⟨q, fun x hx ↦ hm hq (hq.trans hx) hx⟩)
  have hs : (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) p) ^ 2 =
      (1 - cdf (gaussianReal 0 1) p) ^ 2 := by
    have : cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) p =
        -(1 - cdf (gaussianReal 0 1) p) := by linarith
    rw [this, neg_sq]
  simp only [mul_one, zero_add] at h
  rw [hs] at h
  have hmean : p * (1 - cdf (gaussianReal 0 1) q) ≤ gaussianPDFReal 0 1 q := by
    have hφp := gaussianPDFReal_pos 0 1 p one_ne_zero
    nlinarith
  rw [gaussianHazard_def, le_div_iff₀ (by linarith)]
  exact hmean

end TauCeti.Probability
