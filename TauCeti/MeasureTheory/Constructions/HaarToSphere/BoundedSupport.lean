/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial functions with bounded support in polar coordinates

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive Haar
measure `μ`. If the profile `f : ℝ → ℝ≥0∞` vanishes almost everywhere beyond a radius `R`, the
polar formula `TauCeti.lintegral_fun_norm_addHaar` for the integral of `x ↦ f ‖x‖` reduces to an
integral over `(0, R]`. If moreover `r ^ (d - 1) f r` is there an integrable real function, this can
be evaluated as an interval integral.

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
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]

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
  have hout : ∫⁻ r in Ioi R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r = 0 :=
    (setLIntegral_congr_fun_ae measurableSet_Ioi
      (hfR.mono fun r h hr ↦ by rw [h hr, mul_zero])).trans lintegral_zero
  have hin : ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r =
      ENNReal.ofReal (∫ r in 0..R, q r) := by
    rw [setLIntegral_congr_fun_ae measurableSet_Ioc hfq, intervalIntegral.integral_of_le hR]
    exact (ofReal_integral_eq_lintegral_ofReal hq'
      ((ae_restrict_iff' measurableSet_Ioc).2 hq0)).symm
  rw [lintegral_fun_norm_addHaar, ← Ioc_union_Ioi_eq_Ioi hR,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), hin, hout, add_zero]

end TauCeti
