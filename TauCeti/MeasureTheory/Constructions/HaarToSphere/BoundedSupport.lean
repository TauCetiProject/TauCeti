/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial functions with bounded support in polar coordinates

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar
measure `μ`. If a profile `f` vanishes beyond a radius `R`, the polar formula
`TauCeti.lintegral_fun_norm_addHaar` for the integral of `x ↦ f ‖x‖` reduces to an integral over
`(0, R]`, which can be evaluated as an interval integral of real functions.

## Main results

* `TauCeti.lintegral_fun_norm_addHaar_of_forall_lt_eq_zero`: `∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫₀ᴿ q`
  for a real function `q ≥ 0` equal to `r ^ (d - 1) f r` on `(0, R]`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The integral of a radial function with bounded support.** If `f : ℝ → ℝ≥0∞` vanishes beyond
the radius `R` and `q ≥ 0` is an integrable real function equal to `r ^ (d - 1) f r` on `(0, R]`,
then `∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫₀ᴿ q`. -/
theorem lintegral_fun_norm_addHaar_of_forall_lt_eq_zero {f : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R)
    (hfR : ∀ r, R < r → f r = 0) {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 R)
    (hq0 : ∀ r ∈ Ioc 0 R, 0 ≤ q r)
    (hfq : ∀ r ∈ Ioc 0 R,
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r = ENNReal.ofReal (q r)) :
    ∫⁻ x, f ‖x‖ ∂μ =
      Module.finrank ℝ E * μ (ball 0 1) * ENNReal.ofReal (∫ r in 0..R, q r) := by
  have hq' : IntegrableOn q (Ioc 0 R) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hq
  -- `f` agrees on `(0, ∞)` with the quotient of `q` by the weight, cut off at `R`.
  have hfm : AEMeasurable f (volume.restrict (Ioi 0)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR, aemeasurable_union_iff]
    refine ⟨(hq'.aemeasurable.ennreal_ofReal.div (g := fun r ↦
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))) (by fun_prop)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_),
      aemeasurable_const.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ (hfR r hr).symm)⟩
    have hr0 : 0 < r ^ (Module.finrank ℝ E - 1) := pow_pos hr.1 _
    rw [Pi.div_apply, ← hfq r hr, mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top]
  have hnorm : ∀ᵐ x ∂μ, f ‖x‖ = hfm.mk f ‖x‖ := by
    filter_upwards [ae_imp_of_ae_restrict (ae_restrict_preimage_norm (μ := μ) measurableSet_Ioi
      hfm.ae_eq_mk), μ.ae_ne 0] with x hx hx0 using hx (norm_pos_iff.2 hx0)
  have hout : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hfR r hr, mul_zero]).trans
      lintegral_zero
  have hin : ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r =
      ENNReal.ofReal (∫ r in 0..R, q r) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc hfq, intervalIntegral.integral_of_le hR]
    exact (ofReal_integral_eq_lintegral_ofReal hq'
      (ae_restrict_of_forall_mem measurableSet_Ioc hq0)).symm
  rw [lintegral_congr_ae hnorm, lintegral_fun_norm_addHaar hfm.measurable_mk,
    ← lintegral_congr_ae (hfm.ae_eq_mk.mono fun r hr ↦ congrArg _ hr), ← Ioc_union_Ioi_eq_Ioi hR,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), hin, hout, add_zero]

end TauCeti
