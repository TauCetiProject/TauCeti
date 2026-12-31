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
# Radial functions in polar coordinates: no measurability, and bounded support

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar
measure `μ`. The polar formula `TauCeti.lintegral_fun_norm_addHaar` for the integral of
`x ↦ f ‖x‖` holds for every profile `f : ℝ → ℝ≥0∞`, measurable or not. If `f` vanishes beyond a
radius `R`, it reduces to an integral over `(0, R]`, which can be evaluated as an interval integral
of real functions.

## Main results

* `TauCeti.lintegral_fun_norm_addHaar_non_measurable`:
  `∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫⁻ r in (0, ∞), r ^ (d - 1) f r` for every `f`.
* `TauCeti.lintegral_fun_norm_addHaar_of_forall_lt_eq_zero`: `∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫₀ᴿ q`
  for a real function `q ≥ 0` equal to `r ^ (d - 1) f r` on `(0, R]`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration of a radial function in polar coordinates**, for nonnegative functions, without a
measurability hypothesis: `∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫⁻ r in (0, ∞), r ^ (d - 1) f r` for every
`f : ℝ → ℝ≥0∞`. The measurable case is `TauCeti.lintegral_fun_norm_addHaar`. -/
theorem lintegral_fun_norm_addHaar_non_measurable (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f ‖x‖ ∂μ = Module.finrank ℝ E * μ (ball 0 1) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  apply le_antisymm
  · -- A measurable minorant of `x ↦ f ‖x‖` is at most `f` along every unit ray.
    obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq (μ := μ) fun x ↦ f ‖x‖
    rw [hfg, lintegral_eq_lintegral_toSphere_lintegral_Ioi hg, ← μ.toSphere_apply_univ, mul_comm,
      ← lintegral_const]
    refine lintegral_mono fun u ↦ setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
    gcongr
    simpa [norm_smul, abs_of_pos (mem_Ioi.1 hr)] using hgf (r • (u : E))
  · -- A measurable minorant of the radial integrand, divided by the weight, is at most `f`.
    obtain ⟨h, hh, hhf, hfh⟩ := exists_measurable_le_lintegral_eq (μ := volume.restrict (Ioi 0))
      fun r ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r
    have hw : ∀ r ∈ Ioi (0 : ℝ), h r = ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        (h r / ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))) := fun r hr ↦
      (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 (pow_pos hr _)).ne' ENNReal.ofReal_ne_top).symm
    rw [hfh, setLIntegral_congr_fun measurableSet_Ioi hw, ← lintegral_fun_norm_addHaar
      (f := fun r ↦ h r / ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))) (by fun_prop)]
    exact lintegral_mono fun x ↦ ENNReal.div_le_of_le_mul' (hhf ‖x‖)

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
  have hout : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hfR r hr, mul_zero]).trans
      lintegral_zero
  have hin : ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r =
      ENNReal.ofReal (∫ r in 0..R, q r) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc hfq, intervalIntegral.integral_of_le hR]
    exact (ofReal_integral_eq_lintegral_ofReal hq'
      (ae_restrict_of_forall_mem measurableSet_Ioc hq0)).symm
  rw [lintegral_fun_norm_addHaar_non_measurable, ← Ioc_union_Ioi_eq_Ioi hR,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), hin, hout, add_zero]

end TauCeti
