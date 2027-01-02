/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm

/-!
# Moment bounds on product measures

If `‖f‖ ≤ L ‖g‖` almost everywhere for a product measure, then the lower integral of `‖f‖²` is at
most `L²` times the iterated lower integral of `‖g‖²`. No measurability is needed, and the integrals
may be infinite.

## Main results

* `TauCeti.lintegral_prod_eNorm_sq_le_of_norm_le_mul`: the bound above.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- If `‖f‖ ≤ L ‖g‖` almost everywhere for `μ.prod ν`, then the lower integral of `‖f‖²` for the
product is at most `L²` times the iterated lower integral of `‖g‖²`. Neither function needs to be
measurable, and the measures are arbitrary. -/
theorem lintegral_prod_eNorm_sq_le_of_norm_le_mul {α β E F : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [SeminormedAddGroup E] [SeminormedAddGroup F] {μ : Measure α}
    {ν : Measure β} {f : α → β → E} {g : α → β → F} {L : ℝ≥0}
    (h : ∀ᵐ p ∂μ.prod ν, ‖f p.1 p.2‖ ≤ L * ‖g p.1 p.2‖) :
    ∫⁻ p, ‖f p.1 p.2‖ₑ ^ 2 ∂μ.prod ν ≤ L ^ 2 * ∫⁻ x, ∫⁻ y, ‖g x y‖ₑ ^ 2 ∂ν ∂μ := by
  calc ∫⁻ p, ‖f p.1 p.2‖ₑ ^ 2 ∂μ.prod ν ≤ ∫⁻ p, L ^ 2 * ‖g p.1 p.2‖ₑ ^ 2 ∂μ.prod ν := by
        refine lintegral_mono_ae (h.mono fun p hp ↦ ?_)
        rw [← mul_pow]
        gcongr
        exact (enorm_le_coe_mul_enorm_iff _ _ _).2 hp
    _ = L ^ 2 * ∫⁻ p, ‖g p.1 p.2‖ₑ ^ 2 ∂μ.prod ν := lintegral_const_mul' _ _ (by finiteness)
    _ ≤ _ := by
        gcongr
        exact lintegral_prod_le _

/-- An affine bound by an arbitrary nonnegative majorant controls the product integral
of the `p`-th power by the iterated moment of the majorant, without measurability assumptions. -/
theorem lintegral_prod_rpow_le_of_le_add_mul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α × β → ℝ≥0∞}
    {g : α → β → ℝ≥0∞} {a L : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    (hH : ∀ᵐ q ∂μ.prod ν, f q ≤ a + L * g q.1 q.2) :
    ∫⁻ q, f q ^ p ∂μ.prod ν ≤
      2 ^ (p - 1) * ((a : ℝ≥0∞) ^ p * ν Set.univ * μ Set.univ + (L : ℝ≥0∞) ^ p *
        ∫⁻ s, ∫⁻ ω, g s ω ^ p ∂ν ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hL : (L : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.coe_ne_top
  calc ∫⁻ q, f q ^ p ∂μ.prod ν
      ≤ ∫⁻ q, 2 ^ (p - 1) * ((a : ℝ≥0∞) ^ p +
          (L : ℝ≥0∞) ^ p * g q.1 q.2 ^ p) ∂μ.prod ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hH] with q hq
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact (ENNReal.rpow_le_rpow hq hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    _ ≤ ∫⁻ s, ∫⁻ ω, 2 ^ (p - 1) * ((a : ℝ≥0∞) ^ p +
          (L : ℝ≥0∞) ^ p * g s ω ^ p) ∂ν ∂μ := lintegral_prod_le _
    _ = _ := by
        simp only [lintegral_const_mul' _ _ h2, lintegral_const_mul' _ _ hL,
          lintegral_add_left measurable_const, lintegral_const]

end TauCeti
