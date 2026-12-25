/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Squared Gaussian radii at a fixed tail ratio

Write `T = 1 - Φ` for the standard Gaussian upper tail. For `0 < c < 1`, let `p(x)`
be the unique radius satisfying `T(p(x)) = c T(x)`. The squared-radius increment
`p(x)² - x²` is strictly increasing on the whole real line and is strictly less than
`-2 log c`. In particular, halving a tail gives an increasing increment bounded by `log 4`.

These comparisons control changes of radii when comparing Gaussian strips and half-spaces.
The statements in terms of tail equations allow their use without introducing a particular
parametrization of the radii.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, Lemma 3 and the proof of Lemma 13, Case 3.
  The fixed tail factor here is arbitrary rather than only one half.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

private theorem tail_level_mem_Ioo {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (x : ℝ) :
    1 - c * (1 - cdf (gaussianReal 0 1) x) ∈ Ioo (0 : ℝ) 1 := by
  have hpos := cdf_gaussianReal_pos 0 one_ne_zero x
  have hlt := cdf_gaussianReal_lt_one 0 one_ne_zero x
  constructor
  · have := mul_le_of_le_one_left (sub_nonneg.2 hlt.le) hc₁
    linarith
  · exact sub_lt_self _ (mul_pos hc (sub_pos.2 hlt))

/-- If the standard Gaussian upper tail at `p` is a fixed fraction `c ∈ (0, 1)` of the
tail at `q`, then `p² - q² < -2 log c`. The radii may have either sign. -/
theorem sq_sub_sq_lt_neg_two_mul_log_of_one_sub_cdf_gaussianReal_eq_mul {p q c : ℝ}
    (hc₁ : c < 1)
    (h : 1 - cdf (gaussianReal 0 1) p = c * (1 - cdf (gaussianReal 0 1) q)) :
    p ^ 2 - q ^ 2 < -2 * Real.log c := by
  have hT := sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero q)
  have hc : 0 < c := (mul_pos_iff_of_pos_right hT).1
    (h ▸ sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero p))
  have hqp : q < p := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 (by
    linarith [mul_lt_of_lt_one_left hT hc₁])
  have hφp := gaussianPDFReal_pos 0 1 p one_ne_zero
  have hφq := gaussianPDFReal_pos 0 1 q one_ne_zero
  have hR := strictAnti_millsRatio hqp
  rw [millsRatio_def, millsRatio_def, div_lt_div_iff₀ hφp hφq, h] at hR
  have hφ : c * gaussianPDFReal 0 1 q < gaussianPDFReal 0 1 p := by
    exact lt_of_mul_lt_mul_left (by nlinarith only [hR]) hT.le
  have hl := Real.log_lt_log (mul_pos hc hφq) hφ
  rw [Real.log_mul hc.ne' hφq.ne', log_gaussianPDFReal, log_gaussianPDFReal] at hl
  norm_num at hl
  linarith

/-- At a fixed factor `c ∈ (0, 1)` between standard Gaussian upper tails, the squared-radius
increment strictly increases with the original radius. No sign restriction on the radii is
needed. -/
theorem sq_sub_sq_lt_sq_sub_sq_of_one_sub_cdf_gaussianReal_eq_mul {p₁ p₂ q₁ q₂ c : ℝ}
    (hc₁ : c < 1) (hq : q₁ < q₂)
    (h₁ : 1 - cdf (gaussianReal 0 1) p₁ = c * (1 - cdf (gaussianReal 0 1) q₁))
    (h₂ : 1 - cdf (gaussianReal 0 1) p₂ = c * (1 - cdf (gaussianReal 0 1) q₂)) :
    p₁ ^ 2 - q₁ ^ 2 < p₂ ^ 2 - q₂ ^ 2 := by
  have hc : 0 < c := (mul_pos_iff_of_pos_right
    (sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero q₁))).1
      (h₁ ▸ sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero p₁))
  let p : ℝ → ℝ := fun x ↦
    (gaussianReal 0 1).quantile (1 - c * (1 - cdf (gaussianReal 0 1) x))
  have hp (x : ℝ) :
      1 - cdf (gaussianReal 0 1) (p x) = c * (1 - cdf (gaussianReal 0 1) x) := by
    rw [cdf_quantile_gaussianReal 0 one_ne_zero (tail_level_mem_Ioo hc hc₁.le x)]
    ring
  have hd (x : ℝ) : HasDerivAt p (millsRatio (p x) / millsRatio x) x := by
    have h := (hasDerivAt_quantile_gaussianReal 0 1
      (tail_level_mem_Ioo hc hc₁.le x)).comp x
        ((((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1).const_mul c).const_sub 1)
    refine h.congr_deriv ?_
    rw [millsRatio_def, millsRatio_def, hp]
    field_simp [(sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero x)).ne',
      (gaussianPDFReal_pos 0 1 x one_ne_zero).ne',
      (gaussianPDFReal_pos 0 1 (p x) one_ne_zero).ne']
    dsimp only [p]
    exact div_self (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hmono : StrictMono fun x ↦ (p x) ^ 2 - x ^ 2 := by
    refine strictMono_of_hasDerivAt_pos
      (fun x ↦ ((hd x).pow 2).sub ((hasDerivAt_id x).pow 2)) fun x ↦ ?_
    have hlt : x < p x := (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 (by
      have hT := sub_pos.2 (cdf_gaussianReal_lt_one 0 one_ne_zero x)
      have h := hp x
      linarith [mul_lt_of_lt_one_left hT hc₁])
    have hR := strictMono_mul_millsRatio hlt
    have hpos := millsRatio_pos x
    norm_num only [id, Nat.reduceSub, pow_one, mul_one]
    rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hpos]
    nlinarith
  have heq₁ : p q₁ = p₁ := (strictMono_cdf_gaussianReal 0 one_ne_zero).injective (by
    linarith [hp q₁])
  have heq₂ : p q₂ = p₂ := (strictMono_cdf_gaussianReal 0 one_ne_zero).injective (by
    linarith [hp q₂])
  simpa only [heq₁, heq₂] using hmono hq

end TauCeti.Probability
