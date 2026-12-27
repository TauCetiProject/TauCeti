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

namespace MeasureTheory.Measure

variable {β : Type*} [MeasurableSpace β]

/-- The partition function with a free endpoint, integrated against the endpoint measure. -/
noncomputable def pointToLine (ν : Measure β) (h : β → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, h y ∂ν

/-- Expand the free-endpoint partition function as an integral. -/
theorem pointToLine_def (ν : Measure β) (h : β → ℝ≥0∞) :
    ν.pointToLine h = ∫⁻ y, h y ∂ν := (rfl)

end MeasureTheory.Measure

namespace AEMeasurable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f : α → ℝ≥0} {g : α → β → ℝ≥0∞} {h : β → ℝ≥0∞}

/-- Integrating out the free endpoint gives an a.e. measurable intermediate weight. -/
theorem mul_pointToLine [SFinite ν]
    (hfg : AEMeasurable (fun p : α × β ↦ (f p.1 : ℝ≥0∞) * g p.1 p.2) (μ.prod ν)) :
    AEMeasurable (fun z ↦ (f z : ℝ≥0∞) * ν.pointToLine (g z)) μ := by
  simp_rw [Measure.pointToLine_def, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact hfg.lintegral_prod_right'

/-- Integrating the intermediate weight recovers the full point-to-line partition function.
Joint a.e. measurability of the product with respect to `μ.prod ν` suffices. -/
theorem lintegral_mul_pointToLine [SFinite μ] [SFinite ν]
    (hfg : AEMeasurable (fun p : α × β ↦ (f p.1 : ℝ≥0∞) * g p.1 p.2) (μ.prod ν))
    (hcomp : ∀ᵐ y ∂ν, ∫⁻ z, (f z : ℝ≥0∞) * g z y ∂μ = h y) :
    ∫⁻ z, (f z : ℝ≥0∞) * ν.pointToLine (g z) ∂μ = ν.pointToLine h := by
  simp_rw [Measure.pointToLine_def, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (lintegral_lintegral_swap hfg).trans (lintegral_congr_ae hcomp)

/-- The one-time point-to-line polymer density has unit mass precisely for a positive,
finite normalizer. No positivity of individual segment weights is required. -/
theorem lintegral_pointToLine_density_eq_one_iff [SFinite μ] [SFinite ν]
    (hfg : AEMeasurable (fun p : α × β ↦ (f p.1 : ℝ≥0∞) * g p.1 p.2) (μ.prod ν))
    (hcomp : ∀ᵐ y ∂ν, ∫⁻ z, (f z : ℝ≥0∞) * g z y ∂μ = h y) :
    (∫⁻ z, (f z : ℝ≥0∞) * ν.pointToLine (g z) / ν.pointToLine h ∂μ) = 1 ↔
      ν.pointToLine h ≠ 0 ∧ ν.pointToLine h ≠ ∞ := by
  simp only [div_eq_mul_inv, lintegral_mul_const'' _ hfg.mul_pointToLine,
    hfg.lintegral_mul_pointToLine hcomp]
  exact ⟨fun e ↦ ENNReal.div_ne_zero.mp (e.trans_ne one_ne_zero),
    fun e ↦ ENNReal.div_self e.1 e.2⟩

end AEMeasurable
