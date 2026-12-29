/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Calculus.Hardy.Radial.LogProfile
import TauCeti.MeasureTheory.Integral.Radial.LogPolar

/-!
# Weighted integrals of logarithmic radial profiles

For the profile `TauCeti.radialLogProfile a g`, which is `r ^ (-a) g(log r)` for `r > 0`, the
integral of the `p`-th power of the radial function `‖x‖ ^ (-a) g(log ‖x‖)` against the power weight
`‖x‖ ^ w` reduces to an integral on the line when the total exponent `-a p + w` is minus the
dimension. This evaluates both sides of the inequalities of Hardy and Rellich on the functions
showing that the constants are best possible.

## Main results

* `TauCeti.lintegral_radialLogProfile_norm_rpow_mul`: the integral is `n μ(B(0, 1)) ∫ |g|^p`.
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- On a nontrivial normed space of dimension `n`, if `-a * p + w = -n`, then the integral of
`|‖x‖ ^ (-a) g(log ‖x‖)|^p ‖x‖ ^ w` is `n μ(B(0, 1)) ∫ |g|^p`. -/
theorem lintegral_radialLogProfile_norm_rpow_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : ℝ → ℝ} (hg : Measurable g) {a p w : ℝ} (hw : -a * p + w = -(finrank ℝ E : ℝ)) :
    ∫⁻ x, ‖radialLogProfile a g ‖x‖‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ w) ∂μ =
      finrank ℝ E * μ (ball 0 1) * ∫⁻ t, ‖g t‖ₑ ^ p := by
  rw [← lintegral_rpow_mul_comp_log_norm_rpow_mul μ hg.eNorm hw]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.ae_ne 0] with x hx
  rw [radialLogProfile_of_pos a g (norm_pos_iff.2 hx), eNorm_mul,
    Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]

end TauCeti
