/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import Mathlib.Dynamics.Ergodic.Conservative
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Functions invariant under a dilation, integrated against `dt / t`

Lebesgue measure on the line has no nonzero integrable periodic function. Through `t = e ^ u` this
says that a function `g ≥ 0` on `(0, ∞)` with `g(r t) = g(t)` for almost every `t`, for a single
ratio `r > 0` with `r ≠ 1`, has integral `0` or `∞` against the multiplicative Haar measure
`dt / t` (`TauCeti.multHaar`).

This is the rigidity behind strict inequalities for dilation-invariant operators on `L^p(dt / t)`:
an extremal function would be invariant under a dilation, so could not have a finite nonzero norm.

## Main results

* `TauCeti.lintegral_multHaar_eq_zero_or_eq_top_of_comp_mul_left_ae_eq`: the integral of a function
  invariant under a dilation is `0` or `∞`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

/-- A function `g ≥ 0` that is almost everywhere invariant under the dilation `t ↦ r t` for one
`r > 0` with `r ≠ 1` has `∫ g dt / t = 0` or `∫ g dt / t = ∞`. No measurability of `g` is needed. -/
theorem lintegral_multHaar_eq_zero_or_eq_top_of_comp_mul_left_ae_eq {g : ℝ → ℝ≥0∞}
    {r : ℝ} (hr0 : 0 < r) (hr : r ≠ 1) (h : (fun t ↦ g (r * t)) =ᵐ[multHaar] g) :
    ∫⁻ t, g t ∂multHaar = 0 ∨ ∫⁻ t, g t ∂multHaar = ⊤ := by
  -- Invariance under `r` is invariance under `r⁻¹`, so we may take `r > 1`.
  wlog hr1 : 1 < r generalizing r
  · have hr1' : r < 1 := lt_of_le_of_ne (not_lt.1 hr1) hr
    refine this (inv_pos.2 hr0) (inv_ne_one.2 hr) ?_ ((one_lt_inv₀ hr0).2 hr1')
    have hmp : MeasurePreserving (r⁻¹ * ·) multHaar multHaar :=
      ⟨measurable_const_mul r⁻¹, map_multHaar_mul_left (inv_pos.2 hr0)⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae h] with t ht
    rw [← ht, mul_inv_cancel_left₀ hr0.ne']
  refine or_iff_not_imp_right.2 fun htop ↦ ?_
  -- The finite measure `ν = g dt / t` is invariant under the dilation, hence recurrent.
  set ν := multHaar.withDensity g
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity htop
  have hν : MeasurePreserving (r * ·) ν ν := by
    refine ⟨measurable_const_mul r, ?_⟩
    have hmap := (measurableEmbedding_mulLeft₀ hr0.ne').map_withDensity_comp (μ := multHaar) g
    rwa [map_multHaar_mul_left hr0, Function.comp_def, withDensity_congr_ae h] at hmap
  -- But the orbit `r ^ n t` of every `t > 0` leaves each interval `(-∞, N)` for good.
  have hrec : ∀ᵐ t ∂ν, ∀ N : ℕ, t ∈ Iio (N : ℝ) → ∃ᶠ n in atTop, (r * ·)^[n] t ∈ Iio (N : ℝ) :=
    ae_all_iff.2 fun N ↦
      hν.conservative.ae_mem_imp_frequently_image_mem measurableSet_Iio.nullMeasurableSet
  have hpos : ∀ᵐ t ∂ν, 0 < t := (withDensity_absolutelyContinuous _ _).ae_le ae_pos_multHaar
  have hfalse : ∀ᵐ _ ∂ν, False := by
    filter_upwards [hrec, hpos] with t ht ht0
    obtain ⟨N, hN⟩ := exists_nat_gt t
    refine ht N hN ?_
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt hr1).atTop_mul_const
      ht0).eventually_ge_atTop (N : ℝ)] with n hn
    simpa [mul_left_iterate] using hn
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    Measure.measure_univ_eq_zero]
  exact ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hfalse)

end TauCeti
