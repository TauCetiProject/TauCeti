/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Lebesgue integral bounds for negative exponentials

Because `ENNReal.expNeg` takes values in `[0, 1]`, integrating `(ENNReal.expNeg (f x) : ℝ≥0∞)`
against an arbitrary measure `μ` is bounded by `μ Set.univ`, and against a zero or probability
measure is bounded by `1`, with no measurability assumption on `f`.

## Main statements

* `TauCeti.lintegral_coe_expNeg_le`: `∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ μ Set.univ`.
* `TauCeti.lintegral_coe_expNeg_le_one`: `∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ 1` when `μ` is a
  zero or probability measure.
* `TauCeti.lintegral_le_of_lintegral_expNeg_le`: comparison of two means through their exponential
  transforms near `0`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Integrating a negative exponential against any measure is bounded by total mass, with no
measurability or finiteness hypothesis. -/
theorem lintegral_coe_expNeg_le (f : α → ℝ≥0∞) :
    ∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ μ Set.univ :=
  (lintegral_mono fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans_eq (by simp)

/-- Integrating a negative exponential against a zero or probability measure gives at most one,
with no measurability hypothesis on the integrand. -/
theorem lintegral_coe_expNeg_le_one [IsZeroOrProbabilityMeasure μ] (f : α → ℝ≥0∞) :
    ∫⁻ x, (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ ≤ 1 :=
  (lintegral_coe_expNeg_le f).trans prob_le_one

open Filter Topology in
/-- Comparison of means through exponential transforms near `0`: if
`𝔼 e^{-T a} ≤ 𝔼 e^{-S b}` along `S → 0` with `T ≤ r S` and `r → 1`, then `𝔼 b ≤ 𝔼 a`. -/
theorem lintegral_le_of_lintegral_expNeg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a b : Ω → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) {S T r : ℕ → ℝ≥0∞} (hS₀ : ∀ n, S n ≠ 0)
    (hS : Tendsto S atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 1))
    (hT : ∀ n, T n ≤ r n * S n)
    (h : ∀ n, ∫⁻ ω, (ENNReal.expNeg (T n * a ω) : ℝ≥0∞) ∂P ≤
      ∫⁻ ω, (ENNReal.expNeg (S n * b ω) : ℝ≥0∞) ∂P) :
    ∫⁻ ω, b ω ∂P ≤ ∫⁻ ω, a ω ∂P := by
  have hsub {u : Ω → ℝ≥0∞} (hu : Measurable u) :
      ∫⁻ ω, (1 - (ENNReal.expNeg (u ω) : ℝ≥0∞)) ∂P =
        P Set.univ - ∫⁻ ω, (ENNReal.expNeg (u ω) : ℝ≥0∞) ∂P := by
    rw [lintegral_sub (by fun_prop) ((lintegral_coe_expNeg_le u).trans_lt (measure_lt_top P _)).ne
      (ae_of_all _ fun ω ↦ ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)), lintegral_one]
  have hlim : Tendsto (fun n ↦ r n * ∫⁻ ω, a ω ∂P) atTop (𝓝 (∫⁻ ω, a ω ∂P)) := by
    simpa using ENNReal.Tendsto.mul_const hr (Or.inl one_ne_zero)
  calc ∫⁻ ω, b ω ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * b ω) : ℝ≥0∞))) atTop ∂P :=
        lintegral_mono fun ω ↦ ENNReal.le_liminf_inv_mul_one_sub_expNeg hS₀ hS (b ω)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, (S n)⁻¹ * (1 - (ENNReal.expNeg (S n * b ω) : ℝ≥0∞)) ∂P) atTop :=
        lintegral_liminf_le fun n ↦ by fun_prop
    _ ≤ liminf (fun n ↦ r n * ∫⁻ ω, a ω ∂P) atTop := by
        refine liminf_le_liminf ((hS.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_)
        rw [lintegral_const_mul _ (by fun_prop), hsub (hb.const_mul _)]
        calc (S n)⁻¹ * (P Set.univ - ∫⁻ ω, (ENNReal.expNeg (S n * b ω) : ℝ≥0∞) ∂P)
            ≤ (S n)⁻¹ * (P Set.univ - ∫⁻ ω, (ENNReal.expNeg (T n * a ω) : ℝ≥0∞) ∂P) := by
              exact mul_le_mul_right (tsub_le_tsub_left (h n) _) _
          _ ≤ (S n)⁻¹ * (r n * S n * ∫⁻ ω, a ω ∂P) := by
              rw [← hsub (ha.const_mul _), ← lintegral_const_mul _ ha]
              gcongr with ω
              exact (ENNReal.one_sub_expNeg_le _).trans (by gcongr; exact hT n)
          _ = r n * ∫⁻ ω, a ω ∂P := by
              rw [mul_comm (r n), mul_assoc, ENNReal.inv_mul_cancel_left (hS₀ n) (ne_top_of_lt hn)]
    _ = ∫⁻ ω, a ω ∂P := hlim.liminf_eq

end TauCeti
