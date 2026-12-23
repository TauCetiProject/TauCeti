/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Mixed norms with a finite probability index

Taking an `Lᵖ` average over a finite probability space and then the same `Lᵖ` seminorm over an
arbitrary measure space costs at most the largest coordinate seminorm. Finite sums allow this
estimate without any σ-finiteness assumption on the second measure.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace MeasureTheory.Measure

/-- A finite probability average of `Lᵖ` functions is bounded in the mixed `Lᵖ(Lᵖ)` seminorm
by the largest coordinate seminorm, on an arbitrary outer measure space. The values and
seminorms may be infinite. -/
theorem eLpNorm_eLpNorm_finite_le_iSup {Ω ι ε : Type*} [MeasurableSpace Ω]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ε] [ContinuousENorm ε] (σ : Measure ι) {μ : Measure Ω}
    [IsProbabilityMeasure σ] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (f : ι → Ω → ε) (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun ω ↦ eLpNorm (fun i ↦ f i ω) p σ) p μ ≤ ⨆ i, eLpNorm (f i) p μ := by
  classical
  let := Fintype.ofFinite ι
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  let g (ω : Ω) := eLpNorm (fun i ↦ f i ω) p σ
  have hg (ω : Ω) : g ω = (∑ i, ‖f i ω‖ₑ ^ p.toReal * σ {i}) ^ (1 / p.toReal) := by
    dsimp only [g]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
      (StronglyMeasurable.of_discrete (f := fun i ↦ f i ω)).aestronglyMeasurable,
      lintegral_fintype]
  have hgm : AEStronglyMeasurable g μ := by
    have he := funext hg
    rw [he]
    exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((hf i).eNorm.pow_const p.toReal).mul_const (σ {i})).pow_const
        (1 / p.toReal)).aestronglyMeasurable
  refine eLpNorm_le_of_lintegral_rpow_le (k := g) hp₀ hp hgm ?_
  simp_rw [eNorm_eq_self, hg, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  rw [lintegral_finsetSum' _ (fun i _ ↦
    ((hf i).eNorm.pow_const _).mul_const _)]
  calc
    _ = ∑ i, eLpNorm (f i) p μ ^ p.toReal * σ {i} := by
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_mul_const'' _ ((hf i).eNorm.pow_const _),
        lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hp (hf i)]
    _ ≤ ∑ i, (⨆ j, eLpNorm (f j) p μ) ^ p.toReal * σ {i} := by
      gcongr with i
      exact le_iSup (fun j ↦ eLpNorm (f j) p μ) i
    _ = (⨆ j, eLpNorm (f j) p μ) ^ p.toReal := by rw [← Finset.mul_sum]; simp

end MeasureTheory.Measure
