/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.OwensT

/-!
# The first Stein derivative of a Lipschitz test function

For the standard Gaussian density `φ` and distribution function `Φ`, the derivative of the
Stein solution of a `K`-Lipschitz test function is bounded by `K g(w)`, where

`g(w) = 2 φ(w) + 2 w (2 Φ(w) - 1) - 2 w² Φ(w) (1 - Φ(w)) / φ(w)`.

This envelope is exact: the test function `x ↦ |x - w|` attains it at `w`. The representation
of the derivative by two integrals of increments of the test function isolates nonnegative
coefficients, whose signs follow from Mills' inequality.

The envelope is also the average `g(w) = ∫₀¹ 4 (1 - s²) / (1 + s²)² φ(w s) ds` of the Gaussian
density against a nonnegative kernel of total mass `2`. Its proof uses Owen's T function at
`a = 1`, `T(w, 1) = Φ(w) (1 - Φ(w)) / 2`, as an antiderivative of `s ↦ φ(w) φ(w s) / (1 + s²)`.
Since `φ(w s)` decreases in `|w|`, so does `g`, and its maximum is `g(0) = 2 φ(0) = √(2/π)`.
This gives the uniform bound `|f_h′| ≤ √(2/π) K`.

## Main results

* `TauCeti.Probability.abs_deriv_steinSolution_le_envelope`: `|f_h′(w)| ≤ K g(w)`.
* `TauCeti.Probability.abs_deriv_steinSolution_abs_sub`: the test function `x ↦ |x - w|`
  attains the envelope at `w`.
* `TauCeti.Probability.steinDerivativeEnvelope_eq_intervalIntegral`: the integral form of `g`.
* `TauCeti.Probability.steinDerivativeEnvelope_le_of_sq_le`,
  `TauCeti.Probability.antitoneOn_steinDerivativeEnvelope`: `g` decreases in `|w|`.
* `TauCeti.Probability.abs_deriv_steinSolution_le`: `|f_h′(w)| ≤ K √(2/π)`.
* `TauCeti.Probability.tendsto_steinSolution_add_div_cocompact` and
  `TauCeti.Probability.tendsto_steinSolution_of_tendsto_div`: since `f_h′` is bounded, the Stein
  equation gives `f_h(w) = -(h(w) - ∫ h dγ) / w + o(1)` as `|w| → ∞`.

## References

* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer, 2011, Lemma 2.4.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), Lemma 2.5.
* D. B. Owen, *Tables for computing bivariate normal probabilities*, Annals of Mathematical
  Statistics 27 (1956), 1075–1090.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal Topology

namespace TauCeti.Probability

/-- The exact pointwise envelope for the first Stein derivative over `1`-Lipschitz tests. -/
noncomputable def steinDerivativeEnvelope (w : ℝ) : ℝ :=
  2 * gaussianPDFReal 0 1 w + 2 * w * (2 * cdf (gaussianReal 0 1) w - 1) -
    2 * w ^ 2 * cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) w) /
      gaussianPDFReal 0 1 w

/-- The closed formula for the first Stein derivative envelope. -/
theorem steinDerivativeEnvelope_def (w : ℝ) :
    steinDerivativeEnvelope w =
      2 * gaussianPDFReal 0 1 w + 2 * w * (2 * cdf (gaussianReal 0 1) w - 1) -
        2 * w ^ 2 * cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) w) /
          gaussianPDFReal 0 1 w := (rfl)

/-- The envelope is even, by symmetry of the standard Gaussian. -/
@[simp]
theorem steinDerivativeEnvelope_neg (w : ℝ) :
    steinDerivativeEnvelope (-w) = steinDerivativeEnvelope w := by
  simp only [steinDerivativeEnvelope_def, gaussianPDFReal_zero_neg,
    cdf_gaussianReal_zero_one_neg]
  ring

/-- A nonnegative-kernel representation of the envelope. The two integrals are the first
absolute moments on the two sides of the evaluation point. -/
theorem steinDerivativeEnvelope_eq_integral (w : ℝ) :
    steinDerivativeEnvelope w =
      (1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
          (∫ t in Iic w, w - t ∂gaussianReal 0 1) +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
          (∫ t in Ioi w, t - w ∂gaussianReal 0 1) := by
  have hφ := (gaussianPDFReal_pos 0 1 w one_ne_zero).ne'
  -- The known solution of the identity test evaluates the left truncated first moment.
  have hid := steinSolution_eq_integral_gaussianReal (id : ℝ → ℝ) w
  simp only [steinSolution_id, Pi.neg_apply, Pi.one_apply, id_eq,
    integral_id_gaussianReal, sub_zero] at hid
  have hleft := (div_eq_iff hφ).mp hid.symm
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hsum := intervalIntegral.integral_Iic_add_Ioi
    (b := w) hi.integrableOn hi.integrableOn
  simp only [integral_id_gaussianReal] at hsum
  have hright : (∫ t in Ioi w, t ∂gaussianReal 0 1) = gaussianPDFReal 0 1 w := by
    linarith
  simp only [integral_sub (integrable_const _).integrableOn hi.integrableOn,
    integral_sub hi.integrableOn (integrable_const _).integrableOn, setIntegral_const,
    smul_eq_mul, ← cdf_eq_real, Measure.measureReal_Ioi_eq_one_sub_cdf, hleft, hright,
    steinDerivativeEnvelope_def]
  field_simp
  ring

/-- A `K`-Lipschitz test function has first Stein derivative bounded by `K` times the
explicit Gaussian envelope. -/
theorem abs_deriv_steinSolution_le_envelope {K : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzWith K h) (w : ℝ) :
    |deriv (steinSolution h) w| ≤ K * steinDerivativeEnvelope w := by
  have hint : Integrable h (gaussianReal 0 1) := IsGaussian.integrable_of_lipschitzWith hh
  have hi : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hL : |∫ t in Iic w, h w - h t ∂gaussianReal 0 1| ≤
      K * ∫ t in Iic w, w - t ∂gaussianReal 0 1 := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((integrable_const w).sub hi).const_mul (K : ℝ)).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    exact (hh.norm_sub_le w t).trans_eq (by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)])
  have hR : |∫ t in Ioi w, h w - h t ∂gaussianReal 0 1| ≤
      K * ∫ t in Ioi w, t - w ∂gaussianReal 0 1 := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((hi.sub (integrable_const w)).const_mul (K : ℝ)).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hh.norm_sub_le w t).trans_eq (by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.le)]
      ring)
  have hα : 0 ≤ 1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w) := by
    have h := one_add_mul_cdf_div_gaussianPDFReal_nonneg (-w)
    simpa only [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg,
      neg_mul, ← sub_eq_add_neg] using h
  have hβ := one_add_mul_cdf_div_gaussianPDFReal_nonneg w
  rw [deriv_steinSolution_eq_integral_sub hint hh.continuous.continuousAt,
    steinDerivativeEnvelope_eq_integral]
  calc |(1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) * _ +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) * _|
      ≤ (1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
          |∫ t in Iic w, h w - h t ∂gaussianReal 0 1| +
        (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
          |∫ t in Ioi w, h w - h t ∂gaussianReal 0 1| := by
            simpa only [abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] using abs_add_le
              ((1 - w * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w)) *
                (∫ t in Iic w, h w - h t ∂gaussianReal 0 1))
              ((1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) *
                (∫ t in Ioi w, h w - h t ∂gaussianReal 0 1))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hL hα, mul_le_mul_of_nonneg_left hR hβ]

/-- The Gaussian envelope is nonnegative at every point. -/
theorem steinDerivativeEnvelope_nonneg (w : ℝ) : 0 ≤ steinDerivativeEnvelope w := by
  have h := abs_deriv_steinSolution_le_envelope
    (LipschitzWith.const' (0 : ℝ) (K := 1)) w
  simpa only [NNReal.coe_one, one_mul, steinSolution_const, deriv_zero, Pi.zero_apply,
    abs_zero] using h

/-- At its corner, the absolute-distance test has Stein derivative equal to the negative
of the envelope. The Stein solution itself is differentiable even at this corner. -/
theorem deriv_steinSolution_abs_sub (w : ℝ) :
    deriv (steinSolution (fun t => |t - w|)) w = -steinDerivativeEnvelope w := by
  have hLip : LipschitzWith 1 (fun t : ℝ => |t - w|) := by
    simpa only [Real.dist_eq] using LipschitzWith.dist_left w
  have hL : (∫ t in Iic w, |t - w| ∂gaussianReal 0 1) =
      ∫ t in Iic w, w - t ∂gaussianReal 0 1 := by
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    ring
  have hR : (∫ t in Ioi w, |t - w| ∂gaussianReal 0 1) =
      ∫ t in Ioi w, t - w ∂gaussianReal 0 1 := by
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      abs_of_nonneg (sub_nonneg.mpr ht.le)
  rw [deriv_steinSolution_eq_integral_sub (IsGaussian.integrable_of_lipschitzWith hLip)
    hLip.continuous.continuousAt, steinDerivativeEnvelope_eq_integral]
  simp only [sub_self, abs_zero, zero_sub, integral_neg, hL, hR]
  ring

/-- The pointwise derivative bound is attained by an absolute-distance test. -/
theorem abs_deriv_steinSolution_abs_sub (w : ℝ) :
    |deriv (steinSolution (fun t => |t - w|)) w| = steinDerivativeEnvelope w := by
  rw [deriv_steinSolution_abs_sub, abs_neg, abs_of_nonneg (steinDerivativeEnvelope_nonneg w)]

/-- The envelope at zero is the first absolute moment of a standard Gaussian. -/
@[simp]
theorem steinDerivativeEnvelope_zero : steinDerivativeEnvelope 0 = √(2 / π) := by
  rw [steinDerivativeEnvelope_eq_integral]
  simp only [zero_mul, sub_zero, zero_sub, add_zero, one_mul]
  have hL : (∫ t in Iic (0 : ℝ), -t ∂gaussianReal 0 1) =
      ∫ t in Iic (0 : ℝ), |t| ∂gaussianReal 0 1 := by
    exact setIntegral_congr_fun measurableSet_Iic fun t ht => (abs_of_nonpos ht).symm
  have hR : (∫ t in Ioi (0 : ℝ), t ∂gaussianReal 0 1) =
      ∫ t in Ioi (0 : ℝ), |t| ∂gaussianReal 0 1 := by
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (abs_of_nonneg ht.le).symm
  rw [hL, hR, intervalIntegral.integral_Iic_add_Ioi]
  · simpa only [NNReal.coe_one, mul_one] using integral_abs_gaussianReal 1
  · exact (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).abs.integrableOn
  · exact (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)).abs.integrableOn

/-- The integrand `s ↦ 4 (1 - s²) / (1 + s²)² φ(w s)` of the integral form of the envelope is
continuous. -/
private theorem continuous_steinDerivativeEnvelope_integrand (w : ℝ) :
    Continuous fun s : ℝ => 4 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2 * gaussianPDFReal 0 1 (w * s) := by
  have hφ : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussianPDFReal 0 1 x).continuousAt
  have hnum : Continuous fun s : ℝ => 4 * (1 - s ^ 2) := by fun_prop
  have hden : Continuous fun s : ℝ => (1 + s ^ 2) ^ 2 := by fun_prop
  exact (hnum.div hden fun s => by positivity).mul (hφ.comp (continuous_const.mul continuous_id))

/-- **The envelope as a Gaussian average.** The envelope is the integral of the standard Gaussian
density at `w s` against the kernel `4 (1 - s²) / (1 + s²)²` on `[0, 1]`, which is nonnegative
there and has total mass `2`. -/
theorem steinDerivativeEnvelope_eq_intervalIntegral (w : ℝ) :
    steinDerivativeEnvelope w =
      ∫ s in (0 : ℝ)..1, 4 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2 * gaussianPDFReal 0 1 (w * s) := by
  have hφ := (gaussianPDFReal_pos 0 1 w one_ne_zero).ne'
  -- An antiderivative of the integrand, with Owen's `T(w, s)` integrating `φ(w s) / (1 + s²)`.
  have hV (s : ℝ) : HasDerivAt (fun s => 4 * s / (1 + s ^ 2) * gaussianPDFReal 0 1 (w * s) +
      4 * w * cdf (gaussianReal 0 1) (w * s) - 4 * w ^ 2 * owensT w s / gaussianPDFReal 0 1 w)
      (4 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2 * gaussianPDFReal 0 1 (w * s)) s := by
    have hs : 1 + s ^ 2 ≠ 0 := by positivity
    have hws := (hasDerivAt_id s).const_mul w
    convert ((((hasDerivAt_id s).const_mul 4).div (((hasDerivAt_id s).pow 2).const_add 1) hs).mul
      ((hasDerivAt_gaussianPDFReal 0 1 (w * s)).comp s hws)).add
      (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (w * s)).comp s hws).const_mul (4 * w)) |>.sub
      (((hasDerivAt_owensT_right w s).const_mul (4 * w ^ 2)).div_const (gaussianPDFReal 0 1 w))
      using 1
    · ext x
      simp
    simp only [Function.comp_apply, Pi.div_apply, Pi.pow_apply, id_eq, NNReal.coe_one,
      exp_neg_sq_mul_one_add_sq_div_two_eq_mul_gaussianPDFReal]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hV s)
      ((continuous_steinDerivativeEnvelope_integrand w).intervalIntegrable _ _),
    owensT_one_right, owensT_zero_right, steinDerivativeEnvelope_def]
  simp only [mul_zero, mul_one, zero_div, cdf_gaussianReal_self 0 one_ne_zero]
  field_simp
  ring

/-- The envelope decreases with `|w|`: if `w² ≤ v²`, then `g(v) ≤ g(w)`. -/
theorem steinDerivativeEnvelope_le_of_sq_le {v w : ℝ} (h : w ^ 2 ≤ v ^ 2) :
    steinDerivativeEnvelope v ≤ steinDerivativeEnvelope w := by
  rw [steinDerivativeEnvelope_eq_intervalIntegral, steinDerivativeEnvelope_eq_intervalIntegral]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_steinDerivativeEnvelope_integrand v).intervalIntegrable _ _)
    ((continuous_steinDerivativeEnvelope_integrand w).intervalIntegrable _ _) fun s hs => ?_
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  refine mul_le_mul_of_nonneg_left (gaussianPDFReal_le_of_sq_le ?_)
    (div_nonneg (by linarith) (by positivity))
  simpa only [sub_zero, mul_pow] using mul_le_mul_of_nonneg_right h (sq_nonneg s)

/-- The envelope is decreasing on `[0, ∞)`. -/
theorem antitoneOn_steinDerivativeEnvelope : AntitoneOn steinDerivativeEnvelope (Ici 0) :=
  fun _ hw _ _ hwv => steinDerivativeEnvelope_le_of_sq_le (pow_le_pow_left₀ hw hwv 2)

/-- The envelope is largest at zero, where it is `√(2/π)`. -/
theorem steinDerivativeEnvelope_le (w : ℝ) : steinDerivativeEnvelope w ≤ √(2 / π) :=
  steinDerivativeEnvelope_zero ▸ steinDerivativeEnvelope_le_of_sq_le (by simpa using sq_nonneg w)

/-- **The uniform first Stein derivative bound.** A `K`-Lipschitz test function has
`|f_h′(w)| ≤ K √(2/π)` at every `w`. The constant is sharp: the test function `x ↦ |x|` attains
it at `0`. -/
theorem abs_deriv_steinSolution_le {K : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith K h) (w : ℝ) :
    |deriv (steinSolution h) w| ≤ K * √(2 / π) :=
  (abs_deriv_steinSolution_le_envelope hh w).trans
    (mul_le_mul_of_nonneg_left (steinDerivativeEnvelope_le w) K.coe_nonneg)

/-- **The Stein solution at infinity.** For a `K`-Lipschitz `h`,
`f_h(w) + (h(w) - ∫ h dγ) / w → 0` as `|w| → ∞`: by the Stein equation the left side is
`f_h′(w) / w` for `w ≠ 0`, and `f_h′` is bounded. -/
theorem tendsto_steinSolution_add_div_cocompact {K : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith K h) :
    Tendsto (fun w => steinSolution h w + (h w - ∫ x, h x ∂gaussianReal 0 1) / w)
      (cocompact ℝ) (𝓝 0) := by
  have hint : Integrable h (gaussianReal 0 1) := IsGaussian.integrable_of_lipschitzWith hh
  have hinv : Tendsto (fun w : ℝ => w⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa only [← Metric.cobounded_eq_cocompact] using tendsto_inv₀_cobounded
  have hbdd : IsBoundedUnder (· ≤ ·) (cocompact ℝ) (norm ∘ deriv (steinSolution h)) :=
    isBoundedUnder_of ⟨K * √(2 / π), fun w => by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using abs_deriv_steinSolution_le hh w⟩
  refine (hinv.zero_mul_isBoundedUnder_le hbdd).congr' ?_
  filter_upwards [isCompact_singleton.compl_mem_cocompact] with w hw
  have hw0 : w ≠ 0 := mem_compl_singleton_iff.1 hw
  rw [deriv_steinSolution hint hh.continuous.continuousAt]
  field_simp
  ring

/-- **The limits of the Stein solution at infinity.** Let `h` be `K`-Lipschitz and let `l` be a
filter converging to infinity. If `(h(w) - ∫ h dγ) / w` tends to `L` along `l`, then `f_h(w)`
tends to `-L`. -/
theorem tendsto_steinSolution_of_tendsto_div {K : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith K h)
    {l : Filter ℝ} (hl : l ≤ cocompact ℝ) {L : ℝ}
    (hq : Tendsto (fun w => (h w - ∫ x, h x ∂gaussianReal 0 1) / w) l (𝓝 L)) :
    Tendsto (steinSolution h) l (𝓝 (-L)) := by
  have h := ((tendsto_steinSolution_add_div_cocompact hh).mono_left hl).sub hq
  rw [zero_sub] at h
  exact h.congr fun w => add_sub_cancel_right _ _

end TauCeti.Probability
