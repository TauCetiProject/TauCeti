/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Distribution formula for the Lorentz gauge

For positive finite exponents `p` and `q`, the `q`-th power of the Lorentz gauge is
`p ∫₀^∞ t^(q-1) μ {‖f‖ > t}^(q/p) dt`. This identity expresses the rearrangement-based
gauge directly in terms of the distribution of the norm. It applies to arbitrary measures,
including when the integrals are infinite, and supplies the tail-integral description of
`L^(p,1)` used in domination estimates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Appendix F, §F.3.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ENorm ε]
  {μ : Measure α} {f : α → ε}

private theorem eLorentzNorm_rpow_eq_weighted_integral
    (hf : AEStronglyMeasurable f μ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q / p - 1)) *
        μ.decreasingRearrangement (‖f ·‖ₑ) t ^ q := by
  rw [eLorentzNorm_eq_eLpNorm hf (ENNReal.ofReal_pos.mpr hp).ne',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top
      (μ.measurable_rpow_mul_decreasingRearrangement _ _).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one, lintegral_multHaar_eq_setLIntegral]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [eNorm_eq_self, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _),
    ← Real.rpow_mul ht.le, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
    Real.rpow_sub ht, Real.rpow_one]
  congr 2
  simp [div_eq_mul_inv, mul_comm]

/-- **Distribution formula for the Lorentz gauge** at positive finite exponents. The equality
holds in `ℝ≥0∞`, with no finiteness assumption on the measure or on either integral. -/
theorem eLorentzNorm_rpow_eq_lintegral_distribution
    (hf : AEStronglyMeasurable f μ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (q - 1)) * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (q / p) := by
  -- The Lorentz weight is a density on the positive half-line.
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (q / p - 1))
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  have hw : Measurable w := by fun_prop
  -- Superlevel sets of the rearrangement are initial intervals.
  have htail (t : ℝ) : ν {s | ENNReal.ofReal t < μ.decreasingRearrangement (‖f ·‖ₑ) s} =
      ENNReal.ofReal (p / q) * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (q / p) := by
    rw [withDensity_apply _
      (measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement _)),
      μ.setOf_lt_decreasingRearrangement,
      ← lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    simpa only [w, one_mul, Real.one_rpow, sub_add_cancel, one_div_div] using
      lintegral_indicator_ofReal_rpow_Ioi (s := q / p - 1)
        (by have := div_pos hq hp; linarith)
        one_pos (μ {x | ENNReal.ofReal t < ‖f x‖ₑ})
  have hν : (∫⁻ t, μ.decreasingRearrangement (‖f ·‖ₑ) t ^ q ∂ν) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q / p - 1)) *
        μ.decreasingRearrangement (‖f ·‖ₑ) t ^ q :=
    lintegral_withDensity_eq_lintegral_mul _ hw
      ((μ.measurable_decreasingRearrangement (‖f ·‖ₑ)).pow_const q)
  -- Layer cake for this weighted measure produces the distribution formula.
  rw [eLorentzNorm_rpow_eq_weighted_integral hf hp hq, ← hν,
    lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν
      (μ.measurable_decreasingRearrangement _).aemeasurable hq]
  simp_rw [htail, mul_right_comm (ENNReal.ofReal (p / q)), mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul hq.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hq.ne']

/-- At secondary exponent one, the Lorentz gauge divided by its primary exponent is the
integral of the `1 / p`-th power of the measures of the norm superlevel sets. -/
theorem eLorentzNorm_one_eq_lintegral_distribution
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLorentzNorm f (ENNReal.ofReal p) 1 μ =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p) := by
  simpa using eLorentzNorm_rpow_eq_lintegral_distribution hf hp zero_lt_one

end TauCeti
