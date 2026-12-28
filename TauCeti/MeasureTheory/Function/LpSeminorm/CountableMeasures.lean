/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# A common dominating measure for countably many finite measures

Countably many finite measures `ν k` are all dominated by a single finite measure, up to constants
which depend on `k`: a weighted sum `∑ k, c k • ν k` with small enough positive weights. The
weights can be chosen so that a given function which is in `Lᵖ(ν k)` for every `k`, `p < ∞`, is
also in `Lᵖ` of the sum. Approximating the function in `Lᵖ` of the dominating measure then
approximates it in all the spaces `Lᵖ(ν k)` at the same rate.

For `p = ∞` there may be no such measure: the essential suprema of the function for the measures
`ν k` can be unbounded.

## Main statements

* `TauCeti.exists_isFiniteMeasure_memLp_forall_le_smul`: the common dominating measure.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1,
  Lemma 1.

## Provenance

The weighted sum of the measures is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Construction.lean` by Rémy Degenne, in the proof of `exists_isApproxSeq`.
There the exponent is `2` and the measures are those of a control process.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α ε κ : Type*} {mα : MeasurableSpace α} [TopologicalSpace ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] [ENorm ε] [Countable κ] {p : ℝ≥0∞}

/-- **A common dominating measure.** If `f` is in `Lᵖ(ν k)` for countably many finite measures
`ν k`, `p < ∞`, then there is a finite measure `μ` such that `f` is in `Lᵖ(μ)` and every `ν k` is at
most a finite multiple of `μ`. -/
theorem exists_isFiniteMeasure_memLp_forall_le_smul (hp : p ≠ ∞) {ν : κ → Measure α}
    [∀ k, IsFiniteMeasure (ν k)] {f : α → ε} (hf : ∀ k, MemLp f p (ν k)) :
    ∃ μ : Measure α, IsFiniteMeasure μ ∧ MemLp f p μ ∧ ∀ k, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ν k ≤ c • μ := by
  -- The weights `δ k` make the masses and the integrals of `‖f‖ᵖ` summable.
  have hw (k : κ) : ν k Set.univ + ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν k ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ?_⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (hf k).eLpNorm_lt_top).ne
  obtain ⟨δ, hδ, hδ_sum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero _ hw
  have hδ_lt : ∑' k, (ν k Set.univ + ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν k) * δ k < ∞ :=
    hδ_sum.trans ENNReal.one_lt_top
  set μ : Measure α := Measure.sum fun k ↦ (δ k : ℝ≥0∞) • ν k
  have hμ : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt ?_ hδ_lt⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_le_tsum fun k ↦ ?_
    rw [smul_apply, smul_eq_mul, mul_comm]
    gcongr
    exact le_self_add
  have hfm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_sum_measure_iff.2 fun k ↦ (hf k).aestronglyMeasurable.smul_measure _
  refine ⟨μ, hμ, ?_, fun k ↦ ⟨(δ k : ℝ≥0∞)⁻¹,
    ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (hδ k).ne'), ?_⟩⟩
  · rcases eq_or_ne p 0 with rfl | hp0
    · exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 (by simp [eLpNorm_exponent_zero hfm])
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp hfm, lintegral_sum_measure]
    refine (tsum_le_tsum fun k ↦ ?_).trans_lt hδ_lt
    rw [lintegral_smul_measure, smul_eq_mul, mul_comm]
    gcongr
    exact le_add_self
  · calc ν k = (δ k : ℝ≥0∞)⁻¹ • (δ k : ℝ≥0∞) • ν k := by
          rw [smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (hδ k).ne')
            ENNReal.coe_ne_top, one_smul]
      _ ≤ (δ k : ℝ≥0∞)⁻¹ • μ := by
          gcongr
          exact Measure.le_sum (fun k ↦ (δ k : ℝ≥0∞) • ν k) k

end TauCeti
