/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Divergence of integrals against a nonintegrable norm power

On a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar measure,
the power `‖x - b‖ ^ a` is not integrable near `b` when `a ≤ -d`. So its integral against a power of
the norm of any function that is continuous and nonzero at `b` is infinite.

## Main results

* `MeasureTheory.Measure.lintegral_enorm_rpow_mul_ofReal_norm_sub_rpow_eq_top`:
  `∫ ‖u‖ ^ p ‖x - b‖ ^ a = ∞` for `a ≤ -d` when `u` is continuous at `b` and `u b ≠ 0`.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Divergence against a nonintegrable norm power.** On a space of dimension `d ≥ 1`, if `u` is
continuous at `b` with `u b ≠ 0` and `a ≤ -d`, then `∫ ‖u‖ ^ p ‖x - b‖ ^ a = ∞`. -/
theorem MeasureTheory.Measure.lintegral_enorm_rpow_mul_ofReal_norm_sub_rpow_eq_top
    [Nontrivial E] {F : Type*} [NormedAddGroup F] (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ)
    {a : ℝ} (ha : a ≤ -(Module.finrank ℝ E : ℝ)) {u : E → F} {b : E} (hu : ContinuousAt u b)
    (hb : u b ≠ 0) : ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x - b‖ ^ a) ∂μ = ∞ := by
  simp_rw [mul_comm (‖u _‖ₑ ^ p)]
  refine LowerSemicontinuousAt.lintegral_mul_eq_top (b := b)
    (ENNReal.continuous_rpow_const.continuousAt.comp hu.eNorm).lowerSemicontinuousAt
    (ENNReal.rpow_pos (eNorm_pos.2 hb) eNorm_ne_top).ne' fun S hS ↦ ?_
  rw [← TauCeti.setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (mu := μ) ha
    (mem_interior_iff_mem_nhds.2 hS)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [μ.ae_ne b] with x hx
  rw [← ofReal_norm, norm_sub_rev,
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx.symm))]
