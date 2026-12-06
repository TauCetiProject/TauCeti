/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# The second derivative of the Stein solution

Let `γ = gaussianReal 0 1`, `Φ = cdf γ` and `φ = gaussianPDFReal 0 1`, and let `f_h` be the
solution `TauCeti.Probability.steinSolution h` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ`. This file shows that the derivative of `f_h` is `2K`-Lipschitz
when `h` is `K`-Lipschitz, the regularity of the Stein solution that Taylor expansions in
Stein's method use.

Where `h` is differentiable, differentiating the Stein equation gives
`f_h''(w) - h′(w) = (1 + w²) f_h(w) + w (h(w) - ∫ h dγ)`. Writing `f_h(w)` and `h(w) - ∫ h dγ`
through the increments `h(w) - h(t)` on either side of `w`, the coefficients have signs given by
the lower Mills ratio bound `w φ(w) ≤ (1 + w²) (1 - Φ(w))` and its reflection, so the right side
is nonpositive whenever `h` is monotone, with no differentiability needed. Integrated, this says
that `w ↦ w f_h(w)` is antitone for monotone `h`. If the slopes of `h` lie in `[a, b]`, applying
this to `h(x) - a x` and `b x - h(x)`, whose Stein solutions are `f_h + a` and `-(f_h + b)`,
bounds the increments of `f_h′ = w f_h + h - ∫ h dγ` by `(b - a)` times those of `w`.

## Main results

* `TauCeti.Probability.one_add_sq_mul_steinSolution_add_mul_nonpos`: for monotone `h`,
  `(1 + w²) f_h(w) + w (h(w) - ∫ h dγ) ≤ 0`.
* `TauCeti.Probability.antitone_mul_steinSolution`: for monotone `h`, `w ↦ w f_h(w)` is
  antitone.
* `TauCeti.Probability.abs_deriv_steinSolution_sub_le`: if `h(x) - a x` and `b x - h(x)` are
  monotone, then `|f_h′(y) - f_h′(x)| ≤ (b - a) |y - x|`.
* `TauCeti.Probability.lipschitzWith_deriv_steinSolution`: for `K`-Lipschitz `h`, `f_h′` is
  `2K`-Lipschitz.
* `TauCeti.Probability.abs_iteratedDeriv_two_steinSolution_le`: for differentiable `h` with
  `a ≤ h′ ≤ b`, `|f_h''| ≤ b - a`.

## References

* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer, 2011, Lemma 2.4, p. 16.
* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, Theorem 1.1 and Lemmas 2.1 and 2.2.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Lemma 2.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability

/-- For a monotone test function `h` integrable against `γ`,
`(1 + w²) f_h(w) + w (h(w) - ∫ h dγ) ≤ 0` at every `w`. If `h` is differentiable, the left
side is `f_h''(w) - h′(w)`, so this says `f_h'' ≤ h′`. -/
theorem one_add_sq_mul_steinSolution_add_mul_nonpos {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (hm : Monotone h) (w : ℝ) :
    (1 + w ^ 2) * steinSolution h w + w * (h w - ∫ x, h x ∂gaussianReal 0 1) ≤ 0 := by
  have hφ := gaussianPDFReal_pos 0 1 w one_ne_zero
  have hi : Integrable (fun t => h w - h t) (gaussianReal 0 1) := (integrable_const _).sub hh
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := w) hi.integrableOn hi.integrableOn
  simp only [integral_sub (integrable_const _) hh, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hsum
  -- For monotone `h`, the increments `h w - h t` are nonnegative left of `w`, nonpositive right.
  have hL : 0 ≤ ∫ t in Iic w, h w - h t ∂gaussianReal 0 1 :=
    setIntegral_nonneg measurableSet_Iic fun t ht => sub_nonneg.2 (hm ht)
  have hR : ∫ t in Ioi w, h w - h t ∂gaussianReal 0 1 ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi fun t ht => sub_nonpos.2 (hm (le_of_lt ht))
  -- The lower Mills ratio bound on both sides of `w` signs the two coefficients.
  have hA := mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf w
  have hB := mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf (-w)
  rw [gaussianPDFReal_zero_neg, cdf_gaussianReal_zero_one_neg, neg_sq, sub_sub_cancel] at hB
  rw [steinSolution_eq_integral_sub hh, ← hsum]
  set Φ := cdf (gaussianReal 0 1) w
  set φ := gaussianPDFReal 0 1 w
  set L := ∫ t in Iic w, h w - h t ∂gaussianReal 0 1
  set R := ∫ t in Ioi w, h w - h t ∂gaussianReal 0 1
  have key : (1 + w ^ 2) * ((Φ * R - (1 - Φ) * L) / φ) + w * (L + R) =
      (R * ((1 + w ^ 2) * Φ + w * φ) + L * (w * φ - (1 + w ^ 2) * (1 - Φ))) / φ := by
    field_simp
    ring
  rw [key]
  refine div_nonpos_of_nonpos_of_nonneg (add_nonpos ?_ ?_) hφ.le
  · exact mul_nonpos_of_nonpos_of_nonneg hR (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos hL (by linarith)

/-- For a monotone test function `h` integrable against `γ`, the function `w ↦ w f_h(w)` is
antitone. -/
theorem antitone_mul_steinSolution {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hm : Monotone h) : Antitone fun w => w * steinSolution h w := by
  intro x y hxy
  have hI := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub
    (ContDiffOn.absolutelyContinuousOnInterval (f := fun u : ℝ => u) (by fun_prop))
    (absolutelyContinuousOnInterval_steinSolution hh x y)
  have hle : ∫ u in x..y, deriv (fun u : ℝ => u) u * steinSolution h u +
      u * deriv (steinSolution h) u ≤ 0 := by
    rw [intervalIntegral.integral_of_le hxy]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_steinSolution hh)] with u hu
    rw [deriv_id'', hu.deriv, Pi.zero_apply]
    linarith [one_add_sq_mul_steinSolution_add_mul_nonpos hh hm u]
  dsimp only
  linarith

/-- Subtracting a linear function from the test function adds its slope to the Stein solution. -/
private theorem steinSolution_sub_mul_id {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1))
    (c : ℝ) : steinSolution (fun x => g x - c * x) = fun w => steinSolution g w + c := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have he : (fun x => g x - c * x) = g - c • id := by
    ext x
    simp
  ext w
  simp [he, steinSolution_sub hg (hid.smul c), steinSolution_smul]

/-- If the increments of `h` have slopes in `[a, b]`, that is, `x ↦ h(x) - a x` and
`x ↦ b x - h(x)` are monotone, then `|f_h′(y) - f_h′(x)| ≤ (b - a) |y - x|`. -/
theorem abs_deriv_steinSolution_sub_le {h : ℝ → ℝ} {a b : ℝ}
    (ha : Monotone fun x => h x - a * x) (hb : Monotone fun x => b * x - h x) (x y : ℝ) :
    |deriv (steinSolution h) y - deriv (steinSolution h) x| ≤ (b - a) * |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y]
    exact this y x (le_of_not_ge hxy)
  -- The increments of `h` have slopes in `[a, b]`, so `h` is Lipschitz.
  have hslope : ∀ {s t : ℝ}, s ≤ t → a * (t - s) ≤ h t - h s ∧ h t - h s ≤ b * (t - s) :=
    fun hst => ⟨by linarith [ha hst], by linarith [hb hst]⟩
  have hbound : ∀ {s t : ℝ}, s ≤ t → |h t - h s| ≤ max |a| |b| * (t - s) := fun {s t} hst => by
    obtain ⟨h₁, h₂⟩ := hslope hst
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le a, le_abs_self b, le_max_left |a| |b|,
      le_max_right |a| |b|, sub_nonneg.2 hst]
  have hLip : LipschitzWith (max |a| |b|).toNNReal h := by
    refine LipschitzWith.of_dist_le' fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 hst)]
      exact hbound hst
    · rw [abs_of_nonneg (sub_nonneg.2 hst)]
      exact hbound hst
  have hint : Integrable h (gaussianReal 0 1) := IsGaussian.integrable_of_lipschitzWith hLip
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  -- `w ↦ w (f_h(w) + a)` and `w ↦ -w (f_h(w) + b)` are antitone.
  have hA := antitone_mul_steinSolution (h := fun x => h x - a * x) (hint.sub (hid.const_mul a))
    ha hxy
  have hneg : steinSolution (fun x => b * x - h x) = fun w => -(steinSolution h w + b) := by
    have he : (fun x => b * x - h x) = fun x => (-h) x - (-b) * x := by
      ext x
      simp only [Pi.neg_apply]
      ring
    rw [he, steinSolution_sub_mul_id hint.neg, ← neg_one_smul ℝ h, steinSolution_smul]
    ext w
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hB := antitone_mul_steinSolution (h := fun x => b * x - h x) ((hid.const_mul b).sub hint)
    hb hxy
  simp only [steinSolution_sub_mul_id hint, hneg] at hA hB
  obtain ⟨h₁, h₂⟩ := hslope hxy
  rw [deriv_steinSolution hint hLip.continuous.continuousAt,
    deriv_steinSolution hint hLip.continuous.continuousAt, abs_of_nonneg (sub_nonneg.2 hxy),
    abs_le]
  constructor <;> nlinarith

/-- **The Lipschitz bound on the Stein derivative.** If `h` is `K`-Lipschitz, then `f_h′` is
`2K`-Lipschitz. See Ross, Lemma 2.5, and Daly, Theorem 1.1 with `k = 0`. -/
theorem lipschitzWith_deriv_steinSolution {K : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith K h) :
    LipschitzWith (2 * K) (deriv (steinSolution h)) := by
  have hslope : ∀ {s t : ℝ}, s ≤ t → |h t - h s| ≤ K * (t - s) := fun {s t} hst => by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)] using hh.dist_le_mul t s
  have ha : Monotone fun x => h x - (-(K : ℝ)) * x := fun s t hst => by
    linarith [(abs_le.1 (hslope hst)).1]
  have hb : Monotone fun x => (K : ℝ) * x - h x := fun s t hst => by
    linarith [(abs_le.1 (hslope hst)).2]
  refine LipschitzWith.of_dist_le_mul fun y x => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat]
  linarith [abs_deriv_steinSolution_sub_le ha hb x y]

/-- **The second Stein derivative of a smooth test function.** If `h` is differentiable with
`a ≤ h′ ≤ b`, then `|f_h''| ≤ b - a`. See Daly, Theorem 1.1 with `k = 0`. -/
theorem abs_iteratedDeriv_two_steinSolution_le {h : ℝ → ℝ} {a b : ℝ} (hd : Differentiable ℝ h)
    (hab : ∀ x, deriv h x ∈ Icc a b) (w : ℝ) :
    |iteratedDeriv 2 (steinSolution h) w| ≤ b - a := by
  have ha : Monotone fun x => h x - a * x :=
    monotone_of_hasDerivAt_nonneg (f' := fun x => deriv h x - a) (fun x => ((hd x).hasDerivAt.sub
      ((hasDerivAt_id' x).const_mul a)).congr_deriv (by ring)) fun x => sub_nonneg.2 (hab x).1
  have hb : Monotone fun x => b * x - h x :=
    monotone_of_hasDerivAt_nonneg (f' := fun x => b - deriv h x) (fun x =>
      (((hasDerivAt_id' x).const_mul b).sub (hd x).hasDerivAt).congr_deriv (by ring))
      fun x => sub_nonneg.2 (hab x).2
  rw [iteratedDeriv_succ, iteratedDeriv_one, ← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' (by linarith [(hab 0).1, (hab 0).2]) (Filter.Eventually.of_forall
    fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_deriv_steinSolution_sub_le ha hb w x

end TauCeti.Probability
