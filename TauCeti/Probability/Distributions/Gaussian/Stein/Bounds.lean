/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Bounds for the Stein solution of bounded and Lipschitz test functions

Let `γ = gaussianReal 0 1`, `Φ = cdf γ` and `φ = gaussianPDFReal 0 1`, and let `f_h` be the
solution `TauCeti.Probability.steinSolution h` of the Stein equation
`f′(w) - w f(w) = h(w) - ∫ h dγ`. If `h` is integrable against `γ` and `|h - ∫ h dγ| ≤ M`
everywhere, then `f_h` is controlled by the Gaussian tail ratio:
`|f_h(w)| ≤ M (1 - Φ(|w|)) / φ(w)`. Mills' ratio bounds this ratio by `√(π/2)`, and `|w|` times it
by `1` (`TauCeti.Probability.one_sub_cdf_abs_div_gaussianPDFReal_le` and
`TauCeti.Probability.abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le`), so `|f_h| ≤ M √(π/2)`,
`|w f_h(w)| ≤ M`, and by the Stein equation in integrated form `f_h` is `2M`-Lipschitz. For an
almost everywhere strongly measurable `h` with values in `[0, 1]` (which is then integrable) this
is the bound `|f_h| ≤ √(π/2)` with the Lipschitz constant `2`.

For the indicator of a half-line `(-∞, z]` the solution has the closed form
`f_z(w) = Φ(min(w, z)) (1 - Φ(max(w, z))) / φ(w)`. It is nonnegative, increasing up to `z` and
decreasing after, so its maximum is `Φ(z) (1 - Φ(z)) / φ(z) ≤ √(2π)/4`, and the version
`w f_z(w) + 1_{w ≤ z} - Φ(z)` of its derivative lies in `[-1, 1]`, so `f_z` is `1`-Lipschitz.

For a `K`-Lipschitz test function, `|f_h| ≤ K`, by comparison with the identity test function
using the two integral forms of the Stein solution.

## Main results

* `TauCeti.Probability.steinSolution_nonpos_of_monotone`: a monotone test function integrable
  against `γ` has a nonpositive Stein solution.
* `TauCeti.Probability.abs_steinSolution_le`: a `K`-Lipschitz test function satisfies `|f_h| ≤ K`.

* `TauCeti.Probability.abs_steinSolution_le_mul_one_sub_cdf_div`: if `h` is integrable against
  `γ` and `|h - ∫ h dγ| ≤ M`, then `|f_h(w)| ≤ M (1 - Φ(|w|)) / φ(w)`.
* `TauCeti.Probability.lipschitzWith_steinSolution_of_abs_le`: if `|w f_h(w) + h(w) - ∫ h dγ| ≤ C`
  everywhere, then `f_h` is `C`-Lipschitz.
* `TauCeti.Probability.abs_steinSolution_le_of_abs_sub_le`: under the same hypotheses as above,
  `|f_h| ≤ M √(π/2)`, `|w f_h(w)| ≤ M`, and `f_h` is `2M`-Lipschitz.
* `TauCeti.Probability.abs_steinSolution_le_of_mem_Icc`: for an almost everywhere strongly
  measurable `h` with values in `[0, 1]`, `|f_h| ≤ √(π/2)` and `f_h` is `2`-Lipschitz.
* `TauCeti.Probability.steinSolution_indicator_Iic_of_le`,
  `TauCeti.Probability.steinSolution_indicator_Iic_of_lt`: the closed form of the Stein solution
  of the indicator of `(-∞, z]`.
* `TauCeti.Probability.steinSolution_indicator_Iic`: for the indicator of `(-∞, z]`,
  `|f_z| ≤ √(2π)/4` and `f_z` is `1`-Lipschitz; `TauCeti.Probability.steinSolution_indicator_Ioi`
  is the same for `(z, ∞)`.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, Theorem 3.3.1, p. 63, and its proof, p. 64; Theorem 3.4.2 and (3.4.1),
  p. 65.
* L. H. Y. Chen, L. Goldstein and Q.-M. Shao, *Normal Approximation by Stein's Method*,
  Springer, 2011, Lemma 2.3, p. 16, and Lemma 2.4, p. 16.
* F. Daly, *Upper bounds for Stein-type operators*, Electronic Journal of Probability 13 (2008),
  566–587, equation (1.6).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability

/-- The integrand of the Stein solution of `h` with `|h - ∫ h dγ| ≤ M` is bounded on every set
`S` by `M` times the integral of `exp (-(t ^ 2 / 2))` over `S`. -/
private theorem abs_setIntegral_steinSolution_integrand_le {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ M) (S : Set ℝ) :
    |∫ t in S, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2))| ≤
      M * (√(2 * π) * ∫ t in S, gaussianPDFReal 0 1 t) := by
  have hg : Integrable fun t : ℝ => M * exp (-(t ^ 2 / 2)) := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul M).congr
      (ae_of_all _ fun t => ?_)
    dsimp only
    congr 2
    ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg.integrableOn (ae_of_all _ fun t => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM t) (exp_pos _).le
  · simp_rw [exp_neg_sq_div_two_eq_mul_gaussianPDFReal, integral_const_mul]

/-- **The Stein solution of a bounded test function.** If `h` is integrable against the standard
normal law `γ` and `|h - ∫ h dγ| ≤ M` everywhere, then `|f_h(w)| ≤ M (1 - Φ(|w|)) / φ(w)`. -/
theorem abs_steinSolution_le_mul_one_sub_cdf_div {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) {M : ℝ}
    (hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ M) (w : ℝ) :
    |steinSolution h w| ≤
      M * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w) := by
  have hS : ∀ (S : Set ℝ) (I : ℝ), ∫ t in S, gaussianPDFReal 0 1 t = I →
      exp (w ^ 2 / 2) * |∫ t in S, (h t - ∫ x, h x ∂gaussianReal 0 1) * exp (-(t ^ 2 / 2))| ≤
        M * (I / gaussianPDFReal 0 1 w) := fun S I hI ↦ by
    refine (mul_le_mul_of_nonneg_left (abs_setIntegral_steinSolution_integrand_le hM S)
      (exp_pos _).le).trans_eq ?_
    rw [hI, div_eq_mul_inv I, ← exp_sq_div_two_mul_sqrt_eq_inv_gaussianPDFReal]
    ring
  rcases le_total w 0 with hw | hw
  · -- For `w ≤ 0` use the integral over `(-∞, w]`, of `φ`-mass `Φ(w) = 1 - Φ(|w|)`.
    rw [steinSolution_def, abs_mul, abs_of_pos (exp_pos _)]
    refine hS _ _ ?_
    rw [← measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero, ← cdf_eq_real,
      abs_of_nonpos hw, cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
  · -- For `w ≥ 0` use the integral over `(w, ∞)`, of `φ`-mass `1 - Φ(w)`.
    rw [steinSolution_eq_neg_integral_Ioi hh, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    refine hS _ _ ?_
    rw [integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero, abs_of_nonneg hw]
    simp [cdf_gaussianReal_zero_one_neg]

/-- **Lipschitz bound from the Stein equation.** If `h` is integrable against the standard normal
law `γ` and the version `w f_h(w) + h(w) - ∫ h dγ` of `f_h′` is bounded by `C` everywhere, then
`f_h` is `C`-Lipschitz. -/
theorem lipschitzWith_steinSolution_of_abs_le {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    {C : ℝ≥0} (hC : ∀ w, |w * steinSolution h w + h w - ∫ x, h x ∂gaussianReal 0 1| ≤ C) :
    LipschitzWith C (steinSolution h) := by
  refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, steinSolution_sub_eq_integral hh x y, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun w _ ↦ by
    rw [Real.norm_eq_abs]
    exact hC w

/-- **Bounds for the Stein solution of a bounded test function.** If `h` is integrable against the
standard normal law `γ` and `|h - ∫ h dγ| ≤ M` everywhere, then `|f_h| ≤ M √(π/2)`,
`|w f_h(w)| ≤ M` for every `w`, and `f_h` is `2M`-Lipschitz. -/
theorem abs_steinSolution_le_of_abs_sub_le {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    {M : ℝ≥0} (hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ M) :
    (∀ w, |steinSolution h w| ≤ M * √(π / 2)) ∧ (∀ w, |w * steinSolution h w| ≤ M) ∧
      LipschitzWith (2 * M) (steinSolution h) := by
  have hf := abs_steinSolution_le_mul_one_sub_cdf_div hh hM
  have hwf : ∀ w, |w * steinSolution h w| ≤ M := fun w ↦ by
    rw [abs_mul]
    calc |w| * |steinSolution h w|
        ≤ |w| * (M * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w)) :=
          mul_le_mul_of_nonneg_left (hf w) (abs_nonneg w)
      _ = M * (|w| * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w)) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
          (abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le w) M.coe_nonneg
      _ = M := mul_one _
  refine ⟨fun w ↦ (hf w).trans (mul_le_mul_of_nonneg_left
    (one_sub_cdf_abs_div_gaussianPDFReal_le w) M.coe_nonneg), hwf, ?_⟩
  -- The version `w f_h(w) + h(w) - ∫ h dγ` of `f_h′` is bounded by `2M`.
  refine lipschitzWith_steinSolution_of_abs_le hh fun w ↦ ?_
  rw [add_sub_assoc, NNReal.coe_mul, NNReal.coe_ofNat]
  exact (abs_add_le _ _).trans (by linarith [hwf w, hM w])

/-- **Indicator-type test functions.** For an `h` with values in `[0, 1]` that is almost everywhere
strongly measurable for the standard normal law (for instance a measurable `h`), the Stein
solution satisfies `|f_h| ≤ √(π/2)` and is `2`-Lipschitz. -/
theorem abs_steinSolution_le_of_mem_Icc {h : ℝ → ℝ} (hm : AEStronglyMeasurable h (gaussianReal 0 1))
    (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    (∀ x, |steinSolution h x| ≤ √(π / 2)) ∧ LipschitzWith 2 (steinSolution h) := by
  have hint : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hm 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh x).1]
      exact (hh x).2)
  -- `h` and its mean both lie in `[0, 1]`.
  have hc : ∫ x, h x ∂gaussianReal 0 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun x ↦ (hh x).1, (integral_mono hint (integrable_const 1)
      fun x ↦ (hh x).2).trans_eq (by simp)⟩
  have hM : ∀ t, |h t - ∫ x, h x ∂gaussianReal 0 1| ≤ ((1 : ℝ≥0) : ℝ) := fun t ↦ by
    rw [NNReal.coe_one, abs_sub_le_iff]
    constructor <;> linarith [(hh t).1, (hh t).2, hc.1, hc.2]
  obtain ⟨hb, -, hL⟩ := abs_steinSolution_le_of_abs_sub_le hint hM
  exact ⟨fun x ↦ (hb x).trans_eq (by simp), by simpa using hL⟩

/-! ### Half-lines -/

/-- `e^{w²/2}` times the integral of `c e^{-t²/2}` over `S` is `c γ(S) / φ(w)`. -/
private theorem exp_mul_setIntegral_const_mul_exp (w c : ℝ) (S : Set ℝ) :
    exp (w ^ 2 / 2) * ∫ t in S, c * exp (-(t ^ 2 / 2)) =
      c * (gaussianReal 0 1).real S / gaussianPDFReal 0 1 w := by
  have hS : ∫ t in S, c * exp (-(t ^ 2 / 2)) = c * √(2 * π) * ∫ t in S, gaussianPDFReal 0 1 t := by
    rw [← integral_const_mul]
    congr 1
    ext t
    rw [exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
    ring
  rw [hS, measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero,
    div_eq_mul_inv _ (gaussianPDFReal 0 1 w), ← exp_sq_div_two_mul_sqrt_eq_inv_gaussianPDFReal]
  ring

/-- The Stein solution of the indicator of `(-∞, z]` at `w ≤ z` is `(1 - Φ(z)) Φ(w) / φ(w)`. -/
theorem steinSolution_indicator_Iic_of_le {z w : ℝ} (hwz : w ≤ z) :
    steinSolution ((Iic z).indicator 1) w =
      (1 - cdf (gaussianReal 0 1) z) * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) := by
  rw [steinSolution_def, Measure.integral_indicator_Iic_one_eq_cdf,
    setIntegral_congr_fun measurableSet_Iic (g := fun t => (1 - cdf (gaussianReal 0 1) z) *
      exp (-(t ^ 2 / 2))) fun t ht => ?_, exp_mul_setIntegral_const_mul_exp, ← cdf_eq_real]
  · ring
  · simp [indicator_of_mem (mem_Iic.2 (le_trans (mem_Iic.1 ht) hwz))]

/-- The Stein solution of the indicator of `(-∞, z]` at `w > z` is `Φ(z) (1 - Φ(w)) / φ(w)`. -/
theorem steinSolution_indicator_Iic_of_lt {z w : ℝ} (hzw : z < w) :
    steinSolution ((Iic z).indicator 1) w =
      cdf (gaussianReal 0 1) z * ((1 - cdf (gaussianReal 0 1) w) / gaussianPDFReal 0 1 w) := by
  have hint : Integrable ((Iic z).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const 1).indicator measurableSet_Iic
  rw [steinSolution_eq_neg_integral_Ioi hint, Measure.integral_indicator_Iic_one_eq_cdf,
    setIntegral_congr_fun measurableSet_Ioi (g := fun t => -cdf (gaussianReal 0 1) z *
      exp (-(t ^ 2 / 2))) fun t ht => ?_, exp_mul_setIntegral_const_mul_exp,
    measureReal_gaussianReal_eq_setIntegral 0 one_ne_zero,
    integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero]
  · rw [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub, cdf_gaussianReal_zero_one_neg]
    ring
  · simp [indicator_of_notMem (notMem_Iic.2 (hzw.trans (mem_Ioi.1 ht)))]

/-- For `w ≤ z`, `0 ≤ (1 - Φ(z)) (1 + w Φ(w)/φ(w)) ≤ 1`. -/
private theorem one_sub_cdf_mul_one_add_mul_mem_Icc {w z : ℝ} (hwz : w ≤ z) :
    (1 - cdf (gaussianReal 0 1) z) *
      (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) ∈ Icc (0 : ℝ) 1 := by
  have hm := one_add_mul_cdf_div_gaussianPDFReal_nonneg w
  have hΦz := cdf_le_one (gaussianReal 0 1) z
  have hΦw := cdf_nonneg (gaussianReal 0 1) w
  have hΦwz : cdf (gaussianReal 0 1) w ≤ cdf (gaussianReal 0 1) z := monotone_cdf _ hwz
  refine ⟨mul_nonneg (by linarith) hm, ?_⟩
  rcases le_total w 0 with hw | hw
  · have : w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hw (div_nonneg hΦw (gaussianPDFReal_nonneg 0 1 w))
    nlinarith
  · -- Mills: `w (1 - Φ(w)) / φ(w) ≤ 1`.
    have hM := abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le w
    rw [abs_of_nonneg hw] at hM
    have hφ := gaussianPDFReal_pos 0 1 w one_ne_zero
    have hk : 0 ≤ w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) :=
      mul_nonneg hw (div_nonneg hΦw hφ.le)
    have e : (1 - cdf (gaussianReal 0 1) w) * (w * (cdf (gaussianReal 0 1) w /
        gaussianPDFReal 0 1 w)) = cdf (gaussianReal 0 1) w * (w * ((1 - cdf (gaussianReal 0 1) w) /
        gaussianPDFReal 0 1 w)) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hM hΦw, hk, e]

/-- The Stein solution of the indicator of `(-∞, z]` takes values in
`[0, Φ(z) (1 - Φ(z)) / φ(z)]`: it is nonnegative, increasing up to `z` and decreasing after. -/
private theorem steinSolution_indicator_Iic_mem_Icc (z w : ℝ) :
    steinSolution ((Iic z).indicator 1) w ∈ Icc 0
      (cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 z) := by
  have hΦz := cdf_le_one (gaussianReal 0 1) z
  have hΦz' := cdf_nonneg (gaussianReal 0 1) z
  have hF : ∀ x, 0 ≤ cdf (gaussianReal 0 1) x / gaussianPDFReal 0 1 x := fun x =>
    div_nonneg (cdf_nonneg _ _) (gaussianPDFReal_nonneg 0 1 x)
  rcases le_or_gt w z with hwz | hzw
  · rw [steinSolution_indicator_Iic_of_le hwz]
    refine ⟨mul_nonneg (by linarith) (hF w), ?_⟩
    calc (1 - cdf (gaussianReal 0 1) z) * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)
        ≤ (1 - cdf (gaussianReal 0 1) z) * (cdf (gaussianReal 0 1) z / gaussianPDFReal 0 1 z) :=
          mul_le_mul_of_nonneg_left (monotone_cdf_div_gaussianPDFReal hwz) (by linarith)
      _ = _ := by ring
  · -- Reflect: `(1 - Φ(x)) / φ(x) = Φ(-x) / φ(-x)`.
    rw [steinSolution_indicator_Iic_of_lt hzw,
      one_sub_cdf_div_gaussianPDFReal_eq_cdf_neg_div w, mul_div_assoc,
      one_sub_cdf_div_gaussianPDFReal_eq_cdf_neg_div z]
    refine ⟨mul_nonneg hΦz' (hF _), ?_⟩
    exact mul_le_mul_of_nonneg_left (monotone_cdf_div_gaussianPDFReal (by linarith)) hΦz'

/-- **Half-line test functions.** For the indicator of a half-line `(-∞, z]`, the Stein solution
satisfies `|f_z| ≤ √(2π)/4` and is `1`-Lipschitz. -/
theorem steinSolution_indicator_Iic (z : ℝ) :
    (∀ x, |steinSolution ((Iic z).indicator 1) x| ≤ √(2 * π) / 4) ∧
      LipschitzWith 1 (steinSolution ((Iic z).indicator 1)) := by
  have hint : Integrable ((Iic z).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const 1).indicator measurableSet_Iic
  refine ⟨fun x => ?_, lipschitzWith_steinSolution_of_abs_le hint fun w => ?_⟩
  · obtain ⟨h0, h1⟩ := steinSolution_indicator_Iic_mem_Icc z x
    rw [abs_of_nonneg h0]
    refine h1.trans ?_
    have hφ := gaussianPDFReal_pos 0 1 z one_ne_zero
    rw [div_le_iff₀ hφ]
    refine (cdf_gaussianReal_mul_one_sub_cdf_le_exp_div_four z).trans_eq ?_
    rw [neg_div, exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
    ring
  · rw [Measure.integral_indicator_Iic_one_eq_cdf, NNReal.coe_one, abs_le]
    rcases le_or_gt w z with hwz | hzw
    · have h := one_sub_cdf_mul_one_add_mul_mem_Icc hwz
      rw [steinSolution_indicator_Iic_of_le hwz, indicator_of_mem (mem_Iic.2 hwz), Pi.one_apply]
      constructor <;> nlinarith [h.1, h.2]
    · -- Reflect `w ↦ -w`, `z ↦ -z`.
      have h := one_sub_cdf_mul_one_add_mul_mem_Icc (neg_le_neg hzw.le)
      rw [← one_sub_cdf_div_gaussianPDFReal_eq_cdf_neg_div w,
        cdf_gaussianReal_zero_one_neg, sub_sub_cancel] at h
      rw [steinSolution_indicator_Iic_of_lt hzw, indicator_of_notMem (notMem_Iic.2 hzw)]
      constructor <;> nlinarith [h.1, h.2]

/-- **Upper half-lines.** The Stein solution of the indicator of `(z, ∞)` is the negative of that
of `(-∞, z]`, so it also satisfies `|f| ≤ √(2π)/4` and is `1`-Lipschitz. -/
theorem steinSolution_indicator_Ioi (z : ℝ) :
    (∀ x, |steinSolution ((Ioi z).indicator 1) x| ≤ √(2 * π) / 4) ∧
      LipschitzWith 1 (steinSolution ((Ioi z).indicator 1)) := by
  -- The constant function `1` has Stein solution `0`.
  have h1 : steinSolution (1 : ℝ → ℝ) = 0 := by
    rw [Pi.one_def]
    exact steinSolution_const 1
  have he : steinSolution ((Ioi z).indicator 1) = -steinSolution ((Iic z).indicator 1) := by
    rw [← compl_Iic, indicator_compl, steinSolution_sub (h₁ := 1) (h₂ := (Iic z).indicator 1)
      (integrable_const 1) ((integrable_const 1).indicator measurableSet_Iic), h1, zero_sub]
  obtain ⟨hb, hL⟩ := steinSolution_indicator_Iic z
  rw [he]
  exact ⟨fun x => by rw [Pi.neg_apply, abs_neg]; exact hb x, hL.neg⟩

/-- The Stein solution of a monotone test function integrable against the standard normal law
is nonpositive. -/
theorem steinSolution_nonpos_of_monotone {h : ℝ → ℝ} (hh : Integrable h (gaussianReal 0 1))
    (hm : Monotone h) (w : ℝ) : steinSolution h w ≤ 0 := by
  rcases le_total (h w) (∫ x, h x ∂gaussianReal 0 1) with hw | hw
  · rw [steinSolution_def]
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (setIntegral_nonpos measurableSet_Iic ?_)
    exact fun t ht => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hm ht).trans hw))
      (exp_pos _).le
  · rw [steinSolution_eq_neg_integral_Ioi hh]
    refine neg_nonpos.mpr (mul_nonneg (exp_pos _).le (setIntegral_nonneg measurableSet_Ioi ?_))
    exact fun t ht => mul_nonneg (sub_nonneg.mpr (hw.trans (hm (le_of_lt ht)))) (exp_pos _).le

/-- For a `K`-Lipschitz test function, the Stein solution has absolute value at most `K`.
See Daly, (1.6) with `j = 1`. -/
theorem abs_steinSolution_le {K : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith K h) (w : ℝ) :
    |steinSolution h w| ≤ K := by
  have hid : MemLp (id : ℝ → ℝ) 1 (gaussianReal 0 1) := memLp_id_gaussianReal 1
  have hKi : Integrable ((K : ℝ) • (id : ℝ → ℝ)) (gaussianReal 0 1) :=
    (memLp_one_iff_integrable.mp hid).smul (K : ℝ)
  have hint : Integrable h (gaussianReal 0 1) :=
    IsGaussian.integrable_of_lipschitzWith hh
  have hmono (f : ℝ → ℝ) (hf : LipschitzWith K f) :
      Monotone ((K : ℝ) • (id : ℝ → ℝ) + f) := by
    intro x y hxy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq]
    have hdist := hf.dist_le_mul y x
    simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    linarith only [(abs_le.mp hdist).1]
  have hplus := hmono h hh
  have hminusNeg := hmono (-h) hh.neg
  have hminus : Monotone ((K : ℝ) • (id : ℝ → ℝ) - h) := by
    simpa only [sub_eq_add_neg] using hminusNeg
  have h₁ := steinSolution_nonpos_of_monotone (hKi.add hint) hplus w
  have h₂ := steinSolution_nonpos_of_monotone (hKi.sub hint) hminus w
  simp only [steinSolution_add hKi hint, steinSolution_sub hKi hint, steinSolution_smul,
    steinSolution_id, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.one_apply,
    smul_eq_mul, mul_neg_one] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TauCeti.Probability
