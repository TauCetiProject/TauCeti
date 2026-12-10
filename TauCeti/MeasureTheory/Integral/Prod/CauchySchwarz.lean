/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Cauchy–Schwarz for integrals over a shared variable

For functions `F` on `α × γ` and `G` on `β × γ` with values in `ℝ≥0∞`, integrating out the shared
variable gives a function `(s, t) ↦ ∫⁻ u, F (s, u) * G (t, u)` on `α × β`, and its square
integral is at most `(∫⁻ F ^ 2) * (∫⁻ G ^ 2)`: Cauchy–Schwarz in `u` for each `(s, t)`, followed
by Tonelli's theorem. This is the bound behind the contraction of two kernels in some of their
variables, such as the contractions of kernels of multiple Wiener–Itô integrals.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

/-- Cauchy–Schwarz for an integral over a shared variable:
`∫∫ (∫ F(s, u) G(t, u) dρ(u))² dμ(s) dν(t) ≤ (∫∫ F²) (∫∫ G²)`. -/
theorem lintegral_sq_lintegral_mul_le [SFinite ν] [SFinite ρ] {F : α × γ → ℝ≥0∞}
    {G : β × γ → ℝ≥0∞} (hF : AEMeasurable F (μ.prod ρ)) (hG : AEMeasurable G (ν.prod ρ)) :
    ∫⁻ z, (∫⁻ u, F (z.1, u) * G (z.2, u) ∂ρ) ^ 2 ∂μ.prod ν ≤
      (∫⁻ z, F z ^ 2 ∂μ.prod ρ) * ∫⁻ z, G z ^ 2 ∂ν.prod ρ := by
  -- Replace `F` and `G` by measurable versions; this changes only null sets of sections.
  have hF' : ∀ᵐ z ∂μ.prod ν, ∫⁻ u, F (z.1, u) * G (z.2, u) ∂ρ =
      ∫⁻ u, hF.mk F (z.1, u) * hG.mk G (z.2, u) ∂ρ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod hF.ae_eq_mk),
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
        (Measure.ae_ae_of_ae_prod hG.ae_eq_mk)] with z hzF hzG
    refine lintegral_congr_ae ?_
    filter_upwards [hzF, hzG] with u huF huG
    rw [huF, huG]
  rw [lintegral_congr_ae (hF'.mono fun z hz ↦ by rw [hz]),
    lintegral_congr_ae (hF.ae_eq_mk.mono fun z hz ↦ by rw [hz]),
    lintegral_congr_ae (hG.ae_eq_mk.mono fun z hz ↦ by rw [hz])]
  have hF2 : Measurable fun z ↦ hF.mk F z ^ 2 := hF.measurable_mk.pow_const 2
  have hG2 : Measurable fun z ↦ hG.mk G z ^ 2 := hG.measurable_mk.pow_const 2
  calc ∫⁻ z, (∫⁻ u, hF.mk F (z.1, u) * hG.mk G (z.2, u) ∂ρ) ^ 2 ∂μ.prod ν
      ≤ ∫⁻ z, (∫⁻ u, hF.mk F (z.1, u) ^ 2 ∂ρ) * ∫⁻ u, hG.mk G (z.2, u) ^ 2 ∂ρ ∂μ.prod ν :=
        lintegral_mono fun z ↦ sq_lintegral_le (by fun_prop) (by fun_prop)
          (Filter.Eventually.of_forall fun u ↦ by rw [mul_pow])
    _ = (∫⁻ z, hF.mk F z ^ 2 ∂μ.prod ρ) * ∫⁻ z, hG.mk G z ^ 2 ∂ν.prod ρ := by
        rw [lintegral_prod_mul (f := fun s ↦ ∫⁻ u, hF.mk F (s, u) ^ 2 ∂ρ)
          (g := fun t ↦ ∫⁻ u, hG.mk G (t, u) ^ 2 ∂ρ) hF2.lintegral_prod_right'.aemeasurable
          hG2.lintegral_prod_right'.aemeasurable, lintegral_prod _ hF2.aemeasurable,
          lintegral_prod _ hG2.aemeasurable]

end TauCeti
