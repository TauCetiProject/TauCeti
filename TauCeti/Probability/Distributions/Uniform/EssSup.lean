/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# The essential supremum of the uniform density

The uniform density on a set `s` of positive finite measure is `(μ s)⁻¹` on `s` and `0` elsewhere,
so its essential supremum is `(μ s)⁻¹`. For the uniform density on `(a, b]` this gives
`(ess sup g)² Var (g(x) dx) = (b - a)⁻² (b - a)² / 12 = 1 / 12`, the equality case of the lower
bound `1/12 ≤ (ess sup g)² Var` for log-concave densities on `ℝ`
(`TauCeti.LogConcave.one_div_twelve_le_essSup_sq_mul_variance`).

## Main results

* `TauCeti.essSup_uniformPDF`: `ess sup (uniformPDF s · μ) = (μ s)⁻¹` when `μ s ≠ 0`.
* `TauCeti.essSup_uniformPDF_sq_mul_variance`: `(ess sup g)² Var (g(x) dx) = 1 / 12` for the uniform
  density on `(a, b]`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-- The essential supremum of the uniform density on a set `s` with `μ s ≠ 0` is `(μ s)⁻¹`. -/
@[simp]
theorem essSup_uniformPDF {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    (hs : NullMeasurableSet s μ) (hμs : μ s ≠ 0) :
    essSup (fun x ↦ pdf.uniformPDF s x μ) μ = (μ s)⁻¹ := by
  have hconst : (μ s)⁻¹ • (1 : α → ℝ≥0∞) = fun _ ↦ (μ s)⁻¹ := by
    ext
    simp
  simp only [pdf.uniformPDF]
  rw [ENNReal.essSup_indicator_eq_essSup_restrict hs, hconst,
    essSup_const _ (by simpa [Measure.restrict_eq_zero] using hμs)]

/-- **The uniform density attains the lower bound:** for the uniform density on `(a, b]`,
`(ess sup g)² Var (g(x) dx) = (b - a)⁻² (b - a)² / 12 = 1 / 12`. -/
theorem essSup_uniformPDF_sq_mul_variance {a b : ℝ} (hab : a < b) :
    (essSup (fun x ↦ pdf.uniformPDF (Ioc a b) x volume) volume).toReal ^ 2 *
      variance id (volume.withDensity fun x ↦ pdf.uniformPDF (Ioc a b) x volume) = 1 / 12 := by
  rw [← TauCeti.Probability.uniformMeasure_eq_withDensity,
    TauCeti.Probability.variance_id_uniformMeasure hab.le,
    essSup_uniformPDF measurableSet_Ioc.nullMeasurableSet (by simp [hab]), Real.volume_Ioc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.2 hab).le]
  have : b - a ≠ 0 := (sub_pos.2 hab).ne'
  field_simp

end TauCeti
