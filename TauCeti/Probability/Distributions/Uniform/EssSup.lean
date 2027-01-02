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

* `TauCeti.Probability.essSup_uniformPDF`: `ess sup (uniformPDF s · μ) = (μ s)⁻¹` when `μ s ≠ 0`.
* `ProbabilityTheory.essSup_rnDeriv_cond`: the density of the conditional measure `μ[|s]` has
  essential supremum `(μ s)⁻¹` when `μ s ≠ 0`.
* `TauCeti.Probability.essSup_uniformPDF_sq_mul_variance`: `(ess sup g)² Var (g(x) dx) = 1 / 12`
  for the uniform density on `(a, b]`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- The essential supremum of the uniform density on a set `s` with `μ s ≠ 0` is `(μ s)⁻¹`.
The set `s` need not be measurable. -/
@[simp]
theorem essSup_uniformPDF {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    (hμs : μ s ≠ 0) : essSup (fun x ↦ pdf.uniformPDF s x μ) μ = (μ s)⁻¹ := by
  refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)) ?_
  · simp only [pdf.uniformPDF_ite]
    split_ifs <;> simp
  · obtain ⟨x, hxs, hx⟩ := ((frequently_ae_mem_iff.2 hμs).and_eventually
      (ENNReal.ae_le_essSup fun x ↦ pdf.uniformPDF s x μ)).exists
    rwa [pdf.uniformPDF_ite, ite_eq_left hxs] at hx

/-- The density of the conditional measure `μ[|s]` on a set `s` of nonzero measure has essential
supremum `(μ s)⁻¹`. For `μ s < ∞`, this is the uniform probability measure on `s`; for `μ s = ∞`
both `μ[|s]` and `(μ s)⁻¹` are zero. The set `s` need not be measurable. -/
@[simp]
theorem _root_.ProbabilityTheory.essSup_rnDeriv_cond {α : Type*} [MeasurableSpace α] {s : Set α}
    {μ : Measure α} (hμs : μ s ≠ 0) : essSup (μ[|s].rnDeriv μ) μ = (μ s)⁻¹ := by
  have h := pdf.uniformPDF_eq_pdf (measurableSet_toMeasurable μ s)
    (pdf.IsUniform.cond (s := s) (μ := μ)).toMeasurable
  rw [pdf_def, Measure.map_id] at h
  rw [← essSup_congr_ae h, essSup_uniformPDF (by rwa [measure_toMeasurable]), measure_toMeasurable]

/-- **The uniform density attains the lower bound:** for the uniform density on `(a, b]`,
`(ess sup g)² Var (g(x) dx) = (b - a)⁻² (b - a)² / 12 = 1 / 12`. -/
theorem essSup_uniformPDF_sq_mul_variance {a b : ℝ} (hab : a < b) :
    (essSup (fun x ↦ pdf.uniformPDF (Ioc a b) x volume) volume).toReal ^ 2 *
      variance id (volume.withDensity fun x ↦ pdf.uniformPDF (Ioc a b) x volume) = 1 / 12 := by
  rw [← uniformMeasure_eq_withDensity, variance_id_uniformMeasure hab.le,
    essSup_uniformPDF (by simp [hab]), Real.volume_Ioc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.2 hab).le]
  have : b - a ≠ 0 := (sub_pos.2 hab).ne'
  field_simp

end TauCeti.Probability
