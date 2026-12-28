/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Point-to-line consistency for directed polymers

Fix the environment, starting point and an intermediate time. Write `f z` for the partition
function up to the intermediate position `z`, `g z y` for the remaining segment and `h y` for
the full point-to-point partition function. Chapman–Kolmogorov integrates out `z`. Integrating
out the free endpoint `y` first instead gives the point-to-line weight at `z`.

Only the first weight is finite. The remaining weights can themselves be endpoint integrals
of infinite mass.

For the free endpoint and the polymer density see T. Alberts, K. Khanin and J. Quastel,
*The continuum directed random polymer*, Definition 4.1 and §5.2.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace AEMeasurable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f : α → ℝ≥0} {g : α → β → ℝ≥0∞} {h : β → ℝ≥0∞}

/-- Integrating out the free endpoint gives an a.e. measurable intermediate weight. -/
theorem mul_pointToLine [SFinite ν]
    (hfg : AEMeasurable (fun p : α × β ↦ (f p.1 : ℝ≥0∞) * g p.1 p.2) (μ.prod ν)) :
    AEMeasurable (fun z ↦ (f z : ℝ≥0∞) * (∫⁻ y, g z y ∂ν)) μ := by
  simp_rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact hfg.lintegral_prod_right'

/-- Integrating the intermediate weight recovers the full point-to-line partition function.
Joint a.e. measurability of the product with respect to `μ.prod ν` suffices. -/
theorem lintegral_mul_pointToLine [SFinite μ] [SFinite ν]
    (hfg : AEMeasurable (fun p : α × β ↦ (f p.1 : ℝ≥0∞) * g p.1 p.2) (μ.prod ν))
    (hcomp : ∀ᵐ y ∂ν, ∫⁻ z, (f z : ℝ≥0∞) * g z y ∂μ = h y) :
    ∫⁻ z, (f z : ℝ≥0∞) * (∫⁻ y, g z y ∂ν) ∂μ = (∫⁻ y, h y ∂ν) := by
  simp_rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (lintegral_lintegral_swap hfg).trans (lintegral_congr_ae hcomp)

/-- The one-time point-to-line polymer density has unit mass precisely for a positive,
finite normalizer. No positivity of individual segment weights is required. -/
theorem lintegral_pointToLine_density_eq_one_iff [SFinite μ] [SFinite ν]
    (hfg : AEMeasurable (fun p : α × β ↦ (f p.1 : ℝ≥0∞) * g p.1 p.2) (μ.prod ν))
    (hcomp : ∀ᵐ y ∂ν, ∫⁻ z, (f z : ℝ≥0∞) * g z y ∂μ = h y) :
    (∫⁻ z, (f z : ℝ≥0∞) * (∫⁻ y, g z y ∂ν) / (∫⁻ y, h y ∂ν) ∂μ) = 1 ↔
      (∫⁻ y, h y ∂ν) ≠ 0 ∧ (∫⁻ y, h y ∂ν) ≠ ∞ := by
  simp only [div_eq_mul_inv, lintegral_mul_const'' _ hfg.mul_pointToLine,
    hfg.lintegral_mul_pointToLine hcomp]
  exact ⟨fun e ↦ ENNReal.div_ne_zero.mp (e.trans_ne one_ne_zero),
    fun e ↦ ENNReal.div_self e.1 e.2⟩

end AEMeasurable
