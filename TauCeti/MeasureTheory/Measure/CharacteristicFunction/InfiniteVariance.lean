/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus

/-!
# Characteristic functions of laws with an infinite second moment

If a probability law on the line has an infinite second moment, the deficit of its squared
characteristic-function modulus, divided by the square of the frequency, tends to infinity at the
origin. Consequently the modulus is bounded near zero by a Gaussian with any prescribed positive
exponent coefficient. This is the small-frequency estimate for the infinite-second-moment case
of the local limit theorems.
-/

public section

open Filter Real MeasureTheory
open TauCeti (integrable_one_sub_cos_mul one_sub_norm_charFun_sq_eq_integral)
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {μ : Measure ℝ}

/-- The difference of two independent samples retains an infinite second moment. -/
private theorem lintegral_sq_map_sub_prod_eq_top [IsFiniteMeasure μ] (hμ : ¬ MemLp id 2 μ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂((μ.prod μ).map fun z ↦ z.1 - z.2) = ∞ := by
  have hne : μ ≠ 0 := fun h ↦ hμ (h ▸ (by simp : MemLp id 2 (0 : Measure ℝ)))
  let : NeZero μ := ⟨hne⟩
  by_contra hfin
  have h := measurable_id.aemeasurable.memLp_two_iff_lintegral_ofReal_sq_ne_top.2 hfin
  have hs := (memLp_map_measure_iff aestronglyMeasurable_id
    measurable_sub.aemeasurable).1 h
  have hint := (memLp_two_iff_integrable_sq (by fun_prop)).1 hs
  -- A square-integrable difference would have a square-integrable translate as a section.
  obtain ⟨y, hy⟩ := hint.prod_left_ae.exists
  have hL : MemLp (fun x : ℝ ↦ x - y) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hy
  exact hμ (MemLp.ae_eq (.of_forall fun x ↦ by simp) (hL.add (memLp_const y)))

variable [IsProbabilityMeasure μ]

/-- For a law with infinite second moment, `(1 - ‖φ(t)‖²) / t²` tends to infinity as
`t → 0` through nonzero frequencies, where `φ` is its characteristic function. -/
theorem tendsto_one_sub_norm_charFun_sq_div_sq (hμ : ¬ MemLp id 2 μ) :
    Tendsto (fun t ↦ (1 - ‖charFun μ t‖ ^ 2) / t ^ 2) (𝓝[≠] 0) atTop := by
  let ρ := (μ.prod μ).map fun z ↦ z.1 - z.2
  let F (t x : ℝ) := ENNReal.ofReal ((1 - cos (t * x)) / t ^ 2)
  have hF (t : ℝ) : Measurable (F t) := by
    dsimp [F]
    fun_prop
  -- The cosine bound applies eventually at every fixed point of the symmetrized law.
  have hpoint (x : ℝ) :
      ENNReal.ofReal (2 / π ^ 2) * ENNReal.ofReal (x ^ 2) ≤ liminf (fun t ↦ F t x) (𝓝[≠] 0) := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t * x| < π :=
      (continuousAt_id.mul_const x).continuousWithinAt.tendsto.abs.eventually_lt_const
        (by simpa using pi_pos)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hsmall, eventually_mem_nhdsWithin] with t ht ht₀
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (sq_pos_of_ne_zero ht₀)]
    linarith [cos_le_one_sub_mul_cos_sq ht.le, mul_pow t x 2]
  have htop : (∫⁻ x, ENNReal.ofReal (2 / π ^ 2) * ENNReal.ofReal (x ^ 2) ∂ρ) = ∞ := by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sq_map_sub_prod_eq_top hμ]
    exact ENNReal.mul_top (by simp [pi_pos])
  have hlim := (lintegral_mono hpoint).trans (lintegral_liminf_le hF (μ := ρ))
  rw [htop, top_le_iff] at hlim
  refine tendsto_atTop.2 fun c ↦ ?_
  have hc : ENNReal.ofReal c < liminf (fun t ↦ ∫⁻ x, F t x ∂ρ) (𝓝[≠] 0) := by
    rw [hlim]
    exact ENNReal.ofReal_lt_top
  filter_upwards [eventually_lt_of_lt_liminf hc] with t ht
  dsimp only [F] at ht
  have hi := (integrable_one_sub_cos_mul (ν := ρ) t).div_const (t ^ 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun x ↦ div_nonneg (sub_nonneg.2 (cos_le_one _)) (sq_nonneg _)),
    integral_div, ← one_sub_norm_charFun_sq_eq_integral] at ht
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp ht).1.le

/-- For a probability law with infinite second moment, the modulus of its characteristic
function is at most `exp (-c * t²)` near the origin for any coefficient `c`. -/
theorem eventually_norm_charFun_le_exp_neg_mul_sq_of_not_memLp
    (hμ : ¬ MemLp id 2 μ) (c : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖charFun μ t‖ ≤ exp (-c * t ^ 2) := by
  have h := (tendsto_atTop.1 (tendsto_one_sub_norm_charFun_sq_div_sq hμ)) (2 * c)
  refine eventually_nhdsWithin_iff.1 h |>.mono fun t ht ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht₀
  · simp
  have hsq := (le_div_iff₀ (sq_pos_of_ne_zero ht₀)).1 (ht ht₀)
  linarith [sq_nonneg (1 - ‖charFun μ t‖), add_one_le_exp (-c * t ^ 2)]

/-- If a probability law has infinite second moment, then `φ(u / √n)ⁿ` tends to zero at every
nonzero `u`, where `φ` is the characteristic function of the law. -/
theorem tendsto_charFun_div_sqrt_pow_zero_of_not_memLp (hμ : ¬ MemLp id 2 μ) {u : ℝ}
    (hu : u ≠ 0) :
    Tendsto (fun n : ℕ ↦ charFun μ (u / √(n : ℝ)) ^ n) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  obtain ⟨b, hb⟩ := (tendsto_exp_atBot.eventually (gt_mem_nhds hε)).exists
  have hfreq : Tendsto (fun n : ℕ ↦ u / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall := hfreq.eventually (eventually_norm_charFun_le_exp_neg_mul_sq_of_not_memLp
    hμ (-b / u ^ 2))
  filter_upwards [hsmall, eventually_ne_atTop 0] with n hn hn₀
  have hsn : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀
  rw [dist_zero_right, norm_of_nonneg (norm_nonneg _), norm_pow]
  calc
    _ ≤ exp (-(-b / u ^ 2) * (u / √(n : ℝ)) ^ 2) ^ n := by gcongr
    _ = exp b := by
      rw [← exp_natCast_mul, div_pow, sq_sqrt (by positivity)]
      congr 1
      field_simp
    _ < ε := hb

end MeasureTheory.Measure
