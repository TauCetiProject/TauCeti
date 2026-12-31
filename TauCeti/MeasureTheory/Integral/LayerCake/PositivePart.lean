/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Layer-cake formulas for positive parts on the real line

For a measure `μ` on `ℝ`, assumed s-finite for the squares, this file writes integrals of the
positive part `(y - s)⁺` and of its square through the half-line masses `μ (-∞, s]` and `μ (t, ∞)`,
integrated in Lebesgue measure.

## Main results

* `MeasureTheory.Measure.lintegral_Ioi_measure_Ioi`: the tail integral `∫_{t > s} μ (t, ∞) dt` is
  the mean of `(y - s)⁺`.
* `MeasureTheory.Measure.lintegral_lintegral_ofReal_max_sub_sq_div_two`: the double integral of
  `((y - x)⁺)² / 2` is `∫ μ (-∞, s] ∫ (y - s)⁺ dμ(y) ds`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- **The tail integral of a distribution function.** For any measure `μ` on `ℝ`,
`∫_{t > s} μ (t, ∞) dt` is the mean `∫ (y - s)⁺ dμ(y)`: the layer-cake formula
`MeasureTheory.lintegral_eq_lintegral_meas_lt` for `y ↦ (y - s)⁺`, with levels shifted by `s`. -/
theorem lintegral_Ioi_measure_Ioi (μ : Measure ℝ) (s : ℝ) :
    ∫⁻ t in Ioi s, μ (Ioi t) = ∫⁻ y, ENNReal.ofReal (y - s) ∂μ := by
  have hshift := (measurePreserving_add_left volume s).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft s) (fun t ↦ μ (Ioi t)) (Ioi s)
  rw [preimage_const_add_Ioi, sub_self] at hshift
  have hlayer := lintegral_eq_lintegral_meas_lt μ (f := fun y ↦ max (y - s) 0)
    (.of_forall fun _ ↦ le_max_right _ _) (by fun_prop)
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le] at hlayer
  rw [← hshift, hlayer]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    rw [TauCeti.setOf_lt_max_sub_zero ht.le]

/-- **The layer-cake formula for the squared positive part of a difference.** For s-finite measures
`μ` and `ν` on `ℝ`,
`∫∫ ((y - x)⁺)² / 2 dν(y) dμ(x) = ∫ μ (-∞, s] ∫ (y - s)⁺ dν(y) ds`. This integrates
`((y - x)⁺)² / 2 = ∫_{s ≥ x} (y - s)⁺ ds` (`TauCeti.lintegral_Ici_ofReal_sub`). -/
theorem lintegral_lintegral_ofReal_max_sub_sq_div_two (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) ∂ν ∂μ =
      ∫⁻ s, μ (Iic s) * ∫⁻ y, ENNReal.ofReal (y - s) ∂ν := by
  set φ : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ y, ENNReal.ofReal (y - s) ∂ν
  have hφ : Measurable φ :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 - p.1))
      (by fun_prop)
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) ∂ν ∂μ
      = ∫⁻ x, ∫⁻ y, (∫⁻ s in Ici x, ENNReal.ofReal (y - s)) ∂ν ∂μ := by
        simp_rw [TauCeti.lintegral_Ici_ofReal_sub]
    _ = ∫⁻ x, (∫⁻ s in Ici x, φ s) ∂μ := by
        refine lintegral_congr fun x ↦ lintegral_lintegral_swap (μ := ν)
          (ν := volume.restrict (Ici x)) ?_
        exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 - p.2)).aemeasurable
    _ = ∫⁻ s, μ (Iic s) * φ s := by
        have h := TauCeti.lintegral_mul_setLIntegral_eq (κ := μ) (μ := volume) (w := 1)
          (R := fun x s : ℝ ↦ x ≤ s) (measurableSet_le measurable_fst measurable_snd)
          hφ.aemeasurable aemeasurable_one
        simpa only [Pi.one_apply, one_mul, Ici_def, Iic_def,
          lintegral_indicator_one measurableSet_Iic] using h

end MeasureTheory.Measure
