/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.Statistics.Experiments.Location
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LpNorm

/-!
# Squared Hellinger distance in a location family

For an absolutely continuous probability density of finite Fisher information,
`TauCeti.sqHellinger_locationLaw_le` bounds the squared Hellinger distance between
translates by a quadratic function of the shift. This allows nearby local alternatives
to be compared even when the shift varies with the sample size.
-/

public section

open MeasureTheory

namespace TauCeti

variable {η η' : ℝ → ℝ}

/-- **Hellinger bound for translates.** For a density of integral one, the squared Hellinger
distance between two translates is at most one quarter of the Fisher integral times the
squared shift. -/
theorem sqHellinger_locationLaw_le (hη : ∀ x, 0 ≤ η x) (h₁ : ∫ x, η x = 1)
    (hη' : ∀ a b, IntervalIntegrable η' volume a b)
    (hac : ∀ x, η x = η 0 + ∫ y in (0 : ℝ)..x, η' y)
    (hfisher : Integrable fun x ↦ η' x ^ 2 / η x) (θ t : ℝ) :
    sqHellinger (locationLaw η θ) (locationLaw η (θ + t)) ≤
      t ^ 2 * (∫ x, η' x ^ 2 / η x) / 4 := by
  have hnn : 0 ≤ᵐ[volume] η := ae_of_all _ hη
  have hp := hnn.isProbabilityMeasure_locationLaw h₁
  have : IsProbabilityMeasure (locationLaw η θ) := hp θ
  have : IsProbabilityMeasure (locationLaw η (θ + t)) := hp (θ + t)
  have hdom := locationLaw_absolutelyContinuous η
  have hr := (integrable_of_integral_eq_one h₁).aemeasurable.toReal_rnDeriv_locationLaw hnn
  obtain ⟨hL, hprim⟩ := memLp_div_two_mul_sqrt_and_integral_eq_sub hη hη' hac hfisher
  -- Centre a window of signed half-width t / 2 between the two arguments of the density.
  have hwin := eLpNorm_intervalIntegral_sub_add_le hL.aestronglyMeasurable one_le_two (t / 2)
  rw [← eLpNorm_comp_sub_right _ (θ + t / 2)] at hwin
  have hi : 0 ≤ ∫ x, η' x ^ 2 / η x :=
    integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hη x)
  rw [mul_div_assoc, ← Real.sqrt_le_sqrt_iff (by positivity),
    ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_sqrt_sqHellinger_eq_eLpNorm (hdom θ) (hdom (θ + t))]
  refine le_trans (le_of_eq ?_) hwin |>.trans ?_
  · refine eLpNorm_congr_ae ?_
    filter_upwards [hr θ, hr (θ + t)] with x hx hx'
    rw [hx, hx', hprim]
    ring_nf
  · rw [hL.eLpNorm_two_eq_ofReal_sqrt_integral]
    simp_rw [Real.norm_eq_abs, sq_abs, div_mul_eq_div_div_swap, div_pow _ (2 : ℝ),
      Real.div_sqrt_sq (hη _)]
    rw [integral_div, abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg t)]
    norm_num

end TauCeti
