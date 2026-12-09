/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of functions of a finitely valued random variable

Under a finite measure `μ`, the integral of `F ∘ Y` for a random variable `Y` with values in a
finite type is the finite sum `∑ b, μ (Y = b) • F b`. No integrability hypothesis is needed:
every function on a finite type is integrable against a finite measure.

## Main results

* `MeasureTheory.integral_comp_eq_sum_measureReal_preimage_singleton`.
* `MeasureTheory.integral_comp_smul_eq_sum_smul_setIntegral_preimage_singleton`: for any measure,
  a factor `c (Y x)` comes out of the integral over each fibre of `Y` as the scalar `c b`.
* `MeasureTheory.sum_norm_setIntegral_preimage_singleton_le`: the integrals of `g` over the
  fibres of `Y` have total norm at most `∫ ‖g‖`.

The statement is adapted from the lean-CKSD project (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Bayes/Basic.lean`.
-/

public section

open MeasureTheory

namespace MeasureTheory

/-- The integral of a function of a random variable with finitely many values is the sum of its
values weighted by their probabilities. -/
theorem integral_comp_eq_sum_measureReal_preimage_singleton {Ω β E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : Ω → β}
    (hY : AEMeasurable Y μ) (F : β → E) :
    ∫ ω, F (Y ω) ∂μ = ∑ b, μ.real (Y ⁻¹' {b}) • F b := by
  rw [← integral_map hY StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp_rw [measureReal_def, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton _)]

section Fibres

variable {α β 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : α → β} {g : α → E}

/-- **Splitting an integral along the fibres of a finitely valued map.** If every fibre of
`Y : α → β`, with `β` finite, is measurable and `g` is integrable, then
`∫ c (Y x) • g x ∂μ = ∑ b, c b • ∫ x in Y ⁻¹' {b}, g x ∂μ` for every `c : β → 𝕜`. -/
theorem integral_comp_smul_eq_sum_smul_setIntegral_preimage_singleton [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (hY : ∀ b, MeasurableSet (Y ⁻¹' {b}))
    (hg : Integrable g μ) (c : β → 𝕜) :
    ∫ x, c (Y x) • g x ∂μ = ∑ b, c b • ∫ x in Y ⁻¹' {b}, g x ∂μ := by
  have hfibre (b : β) : Set.EqOn (fun x ↦ c (Y x) • g x) (fun x ↦ c b • g x) (Y ⁻¹' {b}) :=
    fun x (hx : Y x = b) ↦ by simp only [hx]
  have hdisj : Pairwise (Function.onFun Disjoint fun b : β ↦ Y ⁻¹' {b}) := fun b b' hbb' ↦
    (Set.disjoint_singleton.2 hbb').preimage Y
  rw [← setIntegral_univ, ← Set.preimage_univ (f := Y), ← Set.iUnion_of_singleton β,
    Set.preimage_iUnion, integral_iUnion_fintype hY hdisj fun b ↦
      IntegrableOn.congr_fun (hg.integrableOn.smul (c b)) (hfibre b).symm (hY b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← integral_smul]
  exact setIntegral_congr_fun (hY b) (hfibre b)

/-- The integrals of an integrable `g` over the measurable fibres of a finitely valued map have
total norm at most `∫ ‖g‖`. -/
theorem sum_norm_setIntegral_preimage_singleton_le (hY : ∀ b, MeasurableSet (Y ⁻¹' {b}))
    (hg : Integrable g μ) :
    ∑ b, ‖∫ x in Y ⁻¹' {b}, g x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := by
  calc ∑ b, ‖∫ x in Y ⁻¹' {b}, g x ∂μ‖
      ≤ ∑ b, ∫ x in Y ⁻¹' {b}, ‖g x‖ ∂μ :=
        Finset.sum_le_sum fun b _ ↦ norm_integral_le_integral_norm _
    _ = ∫ x, ‖g x‖ ∂μ := by
        simpa using (integral_comp_smul_eq_sum_smul_setIntegral_preimage_singleton hY hg.norm
          fun _ ↦ (1 : ℝ)).symm

end Fibres

end MeasureTheory
