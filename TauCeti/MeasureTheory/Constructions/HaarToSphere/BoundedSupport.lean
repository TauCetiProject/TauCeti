/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.Trim

/-!
# Radial functions with bounded support in polar coordinates

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar
measure `μ`. If the profile `f : ℝ → ℝ≥0∞` vanishes almost everywhere beyond a radius `R`, the
polar formula `TauCeti.lintegral_fun_norm_addHaar` for the integral of `x ↦ f ‖x‖` reduces to an
integral over `(0, R]`. If moreover `r ^ (d - 1) f r` is there an integrable real function, this can
be evaluated as an interval integral. The measure may be defined on a finer `σ`-algebra than the
Borel one.

## Main results

* `TauCeti.lintegral_fun_norm_addHaar_of_ae_lt_eq_zero`: `∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫₀ᴿ q`
  for a real function `q`, integrable on `(0, R]` and almost everywhere there nonnegative and equal
  to `r ^ (d - 1) f r`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The integral of a radial function with bounded support.** If `f : ℝ → ℝ≥0∞` vanishes almost
everywhere beyond the radius `R`, and `q` is a real function that is integrable on `(0, R]` and
almost everywhere there nonnegative and equal to `r ^ (d - 1) f r`, then
`∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫₀ᴿ q`. -/
theorem lintegral_fun_norm_addHaar_of_ae_lt_eq_zero {f : ℝ → ℝ≥0∞} {R : ℝ} (hR : 0 ≤ R)
    (hfR : ∀ᵐ r, R < r → f r = 0) {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 R)
    (hq0 : ∀ᵐ r, r ∈ Ioc 0 R → 0 ≤ q r)
    (hfq : ∀ᵐ r, r ∈ Ioc 0 R →
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r = ENNReal.ofReal (q r)) :
    ∫⁻ x, f ‖x‖ ∂μ =
      Module.finrank ℝ E * μ (ball 0 1) * ENNReal.ofReal (∫ r in 0..R, q r) := by
  have hq' : IntegrableOn q (Ioc 0 R) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hq
  -- On `(0, ∞)`, `f` is almost everywhere equal to a measurable function: up to `R` the quotient of
  -- `q` by the weight, and `0` beyond `R`.
  have hfm : AEMeasurable f (volume.restrict (Ioi 0)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR, aemeasurable_union_iff]
    refine ⟨(hq'.aemeasurable.ennreal_ofReal.div (g := fun r ↦
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))) (by fun_prop)).congr
        ((ae_restrict_iff' measurableSet_Ioc).2 (hfq.mono fun r hr hr0 ↦ ?_)),
      aemeasurable_const.congr
        ((ae_restrict_iff' measurableSet_Ioi).2 (hfR.mono fun r h hr ↦ (h hr).symm))⟩
    rw [Pi.div_apply, ← hr hr0, mul_comm, ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.2 (pow_pos hr0.1 _)).ne' ENNReal.ofReal_ne_top]
  -- Neither side changes when `μ` is restricted to the Borel sets.
  have hm := OpensMeasurableSpace.borel_le (X := E)
  have hμ := μ.isAddHaarMeasure_trim_borel
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hnorm : ∀ᵐ x ∂μ.trim hm, f ‖x‖ = hfm.mk f ‖x‖ := by
    filter_upwards [quasiMeasurePreserving_norm.ae
      ((ae_restrict_iff' measurableSet_Ioi).1 hfm.ae_eq_mk), (μ.trim hm).ae_ne 0] with x hx hx0
      using hx (norm_pos_iff.2 hx0)
  have hout : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r = 0 :=
    (setLIntegral_congr_fun_ae measurableSet_Ioi
      (hfR.mono fun r h hr ↦ by rw [h hr, mul_zero])).trans lintegral_zero
  have hin : ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r =
      ENNReal.ofReal (∫ r in 0..R, q r) := by
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc hfq, intervalIntegral.integral_of_le hR]
    exact (ofReal_integral_eq_lintegral_ofReal hq'
      ((ae_restrict_iff' measurableSet_Ioc).2 hq0)).symm
  rw [← trim_measurableSet_eq hm measurableSet_ball,
    ← lintegral_trim_ae hm ⟨_, hfm.measurable_mk.comp measurable_norm, hnorm⟩,
    lintegral_congr_ae hnorm, lintegral_fun_norm_addHaar hfm.measurable_mk,
    ← lintegral_congr_ae (hfm.ae_eq_mk.mono fun r hr ↦ congrArg _ hr), ← Ioc_union_Ioi_eq_Ioi hR,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), hin, hout, add_zero]

end TauCeti
