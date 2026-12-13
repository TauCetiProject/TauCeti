/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating ball averages over scales

Integrating a nonnegative function over balls and then integrating the radius against a power
of `dt / t` gives an integral against a power of the distance. For a Haar measure on a
finite-dimensional normed space, normalization by the measure of the ball gives

`∫ t^(-a) (⨍⁻ x in B(0,t), u x) dt/t =
  (dim E + a)⁻¹ μ(B(0,1))⁻¹ ∫ u x / ‖x‖^(dim E + a) dμ(x)`.

The lower average over a ball is a measurable function of the radius
(`TauCeti.measurable_setLAverage_ball`), so these averages can be integrated over scales.
Jensen's inequality then bounds the scale integral of the `p`-th power of a ball average by
the distance-weighted integral of `u^p`. Applied to translation increments, this controls the
average modulus of continuity by the Gagliardo–Slobodeckij energy.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573, §2.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

/-- Integrating ball integrals over their radii against `t^(-a) dt/t` gives the kernel
`dist(x,c)^(-a) / a`. The centre is assumed to have measure zero. -/
theorem lintegral_rpow_mul_setLIntegral_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {u : X → ℝ≥0∞} (hu : Measurable u) (c : X) (hc : μ {c} = 0) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-a)) * (∫⁻ x in ball c t, u x ∂μ) ∂multHaar =
      ENNReal.ofReal a⁻¹ * ∫⁻ x, ENNReal.ofReal (dist x c ^ (-a)) * u x ∂μ := by
  let K : ℝ → X → ℝ≥0∞ := fun t x ↦
    if dist x c < t then ENNReal.ofReal (t ^ (-a)) * u x else 0
  have hK : Measurable (Function.uncurry K) := by
    exact Measurable.ite (measurableSet_lt (measurable_snd.dist measurable_const) measurable_fst)
      ((measurable_fst.pow_const _).ennreal_ofReal.mul (hu.comp measurable_snd)) measurable_const
  have hball (t : ℝ) : ENNReal.ofReal (t ^ (-a)) * (∫⁻ x in ball c t, u x ∂μ) =
      ∫⁻ x, K t x ∂μ := by
    classical
    rw [← lintegral_const_mul _ hu, ← lintegral_indicator measurableSet_ball]
    simp only [K, Set.indicator_apply, Metric.mem_ball]
  simp_rw [hball]
  rw [lintegral_lintegral_swap hK.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  have hne : μ {x | ¬x ≠ c} = 0 := by simpa using hc
  filter_upwards [ae_iff.2 hne] with x hx
  have hxc : 0 < dist x c := dist_pos.mpr hx
  have heq : (fun t ↦ K t x) = (Ioi (dist x c)).indicator
      (fun t ↦ ENNReal.ofReal (t ^ (-a)) * u x) := by
    funext t
    simp only [K, Set.indicator_apply, Set.mem_Ioi]
  rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop),
    Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := multHaar)),
    lintegral_Ici_multHaar_rpow_neg ha hxc, ENNReal.ofReal_mul (by positivity)]
  ring

/-- The lower average of any function over the ball `B(c, t)` is a measurable function of the
radius `t`: the integral over the ball and the measure of the ball are both monotone in `t`. -/
theorem measurable_setLAverage_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ≥0∞) (c : X) :
    Measurable fun t : ℝ ↦ ⨍⁻ x in ball c t, u x ∂μ := by
  simp only [setLAverage_eq]
  exact (Monotone.measurable fun _ _ hab ↦ lintegral_mono_set (ball_subset_ball hab)).div
    (Monotone.measurable fun _ _ hab ↦ measure_mono (ball_subset_ball hab))

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The scale integral of normalized ball averages is an integral against a power of the norm.
The exponent may be negative, provided it is greater than minus the dimension. -/
theorem lintegral_rpow_mul_setLAverage_ball {u : E → ℝ≥0∞} (hu : Measurable u) {a : ℝ}
    (ha : 0 < (Module.finrank ℝ E : ℝ) + a) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-a)) * (⨍⁻ x in ball (0 : E) t, u x ∂μ) ∂multHaar =
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) + a)⁻¹ / μ (ball (0 : E) 1)) *
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + a))) * u x ∂μ := by
  have hscale {t : ℝ} (ht : 0 < t) :
      ENNReal.ofReal (t ^ (-a)) * (ENNReal.ofReal (t ^ Module.finrank ℝ E))⁻¹ =
        ENNReal.ofReal (t ^ (-((Module.finrank ℝ E : ℝ) + a))) := by
    rw [← ENNReal.ofReal_inv_of_pos (pow_pos ht _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    congr 2
    ring
  calc
    _ = (μ (ball (0 : E) 1))⁻¹ * ∫⁻ t,
        ENNReal.ofReal (t ^ (-((Module.finrank ℝ E : ℝ) + a))) *
          (∫⁻ x in ball (0 : E) t, u x ∂μ) ∂multHaar := by
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (measure_ball_pos μ 0 one_pos).ne')]
      apply lintegral_congr_ae
      filter_upwards [ae_pos_multHaar] with t ht
      rw [setLAverage_eq, μ.addHaar_ball_of_pos _ ht, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)]
      calc
        _ = (μ (ball (0 : E) 1))⁻¹ *
            (ENNReal.ofReal (t ^ (-a)) * (ENNReal.ofReal (t ^ Module.finrank ℝ E))⁻¹) *
              (∫⁻ x in ball (0 : E) t, u x ∂μ) := by ring
        _ = _ := by rw [hscale ht]; ring
    _ = _ := by
      rw [lintegral_rpow_mul_setLIntegral_ball hu 0 (measure_singleton 0) ha]
      simp only [dist_zero_right, div_eq_mul_inv]
      ring

/-- Jensen's inequality integrated over ball radii. For `p ≥ 1`, the scale integral of the
`p`-th power of a ball average is controlled by the norm-weighted integral of the `p`-th power. -/
theorem lintegral_rpow_mul_setLAverage_rpow_le {u : E → ℝ≥0∞} (hu : Measurable u)
    {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < (Module.finrank ℝ E : ℝ) + a) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-a)) * (⨍⁻ x in ball (0 : E) t, u x ∂μ) ^ p ∂multHaar ≤
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) + a)⁻¹ / μ (ball (0 : E) 1)) *
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + a))) * u x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (t ^ (-a)) *
        (⨍⁻ x in ball (0 : E) t, u x ^ p ∂μ) ∂multHaar :=
      lintegral_mono fun t ↦ mul_le_mul_right (rpow_laverage_le_laverage_rpow hp) _
    _ = _ := lintegral_rpow_mul_setLAverage_ball (hu.pow_const _) ha

end Haar

end TauCeti
