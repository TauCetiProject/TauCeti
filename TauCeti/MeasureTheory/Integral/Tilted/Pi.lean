/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Means over independent samples of a random tilted measure

Let `μ` be a measure on a countable set `S`, and let `y` be a random function on `S`. This file
studies the means over independent samples ("replicas") `σ r`, `r : R`, of the random measure
`μ.tilted y`, which is proportional to `exp (y s) dμ(s)`. These are the integrals over
`Measure.pi fun _ : R ↦ μ.tilted (y · ω)`. They depend measurably on the function `y`, and the
expectation of such a mean is the sum over the values `s` of one replica `σ r₀`.

Nothing is assumed on `μ`. If `exp ∘ y` is not integrable, then the tilted measure is zero.

## Main results

* `MeasureTheory.stronglyMeasurable_integral_pi_tilted`: the mean over replicas is a strongly
  measurable function of the exponent.
* `MeasureTheory.integrable_measureReal_tilted_singleton` and
  `MeasureTheory.summable_integral_measureReal_tilted_singleton`: the mass of `s` under a random
  tilted measure is integrable, and the expected masses are summable.
* `MeasureTheory.hasSum_integral_integral_pi_tilted`: the expected mean of `ξ (σ r₀) φ(σ)`, where
  `ξ s` is random and `φ` is bounded, is the sum over `s` of the parts where `σ r₀ = s`.
* `MeasureTheory.hasSum_integral_integral_pi_tilted_of_bounded`: the case `ξ = 1`.
-/

public section

open Real Set

namespace MeasureTheory

variable {S R Ω F : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Fintype R] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure S}
  {P : Measure Ω}

/-- On a countable space, the mean over replicas depends measurably on the exponent. -/
theorem stronglyMeasurable_integral_pi_tilted (φ : (R → S) → F) :
    StronglyMeasurable fun f : S → ℝ ↦ ∫ σ, φ σ ∂Measure.pi fun _ ↦ μ.tilted f := by
  by_cases hσ : SigmaFinite μ; swap
  · simp only [Measure.tilted_of_not_sigmaFinite hσ]
    exact stronglyMeasurable_const
  have hf : Measurable (Function.uncurry fun (f : S → ℝ) (σ : R → S) ↦ ∑ r, f (σ r)) :=
    measurable_from_prod_countable_left fun σ ↦
      Finset.measurable_fun_sum _ fun r _ ↦ measurable_pi_apply (σ r)
  simp only [Measure.pi_tilted]
  exact (StronglyMeasurable.of_discrete (f := φ)).integral_measure.comp_measurable
    ((Measure.pi fun _ : R ↦ μ).measurable_tilted hf)

/-- The mass of `s` under the random measure `μ.tilted (y · ω)` is integrable. -/
theorem integrable_measureReal_tilted_singleton [IsFiniteMeasure P] {y : S → Ω → ℝ}
    (hy : ∀ s, AEMeasurable (y s) P) (s : S) :
    Integrable (fun ω ↦ (μ.tilted (y · ω)).real {s}) P := by
  have hm : Measurable fun f : S → ℝ ↦ (μ.tilted f).real {s} :=
    ((Measure.measurable_coe (measurableSet_singleton s)).comp (μ.measurable_tilted
      (measurable_from_prod_countable_left measurable_pi_apply))).ennreal_toReal
  refine .of_bound (hm.comp_aemeasurable (AEMeasurable.of_eval hy)).aestronglyMeasurable 1
    (.of_forall fun ω ↦ ?_)
  rw [norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- The expected masses of the points `s` under the random measure `μ.tilted (y · ω)` are
summable. -/
theorem summable_integral_measureReal_tilted_singleton [IsFiniteMeasure P] {y : S → Ω → ℝ}
    (hy : ∀ s, AEMeasurable (y s) P) :
    Summable fun s ↦ ∫ ω, (μ.tilted (y · ω)).real {s} ∂P := by
  refine summable_of_sum_le (c := P.real univ) (fun s ↦ integral_nonneg fun _ ↦
    measureReal_nonneg) fun u ↦ ?_
  rw [← integral_finsetSum _ fun s _ ↦ integrable_measureReal_tilted_singleton hy s]
  simp only [sum_measureReal_singleton]
  exact (integral_mono_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg)
    (integrable_const 1) (.of_forall fun _ ↦ measureReal_le_one)).trans_eq (by simp)

/-- **Decomposition by the value of one replica.** Let `φ` be a bounded function of the replicas,
and let the `ξ s` be random variables such that the expected mean of `|ξ s|` is finite, that is,
`∑ s, E |ξ s| (μ.tilted y) {s} < ∞`. Then the expected mean of `ξ (σ r₀) φ(σ)` is the sum over the
values `s` of `E [ξ s ⟨φ(σ); σ r₀ = s⟩]`, where `⟨·⟩` is the mean over the replicas. -/
theorem hasSum_integral_integral_pi_tilted {y : S → Ω → ℝ}
    (hy : ∀ s, AEMeasurable (y s) P) (r₀ : R) {φ : (R → S) → F} {M : ℝ}
    (hφ : ∀ σ, ‖φ σ‖ ≤ M) {ξ : S → Ω → ℝ} (hξ : ∀ s, AEStronglyMeasurable (ξ s) P)
    (hi : ∀ s, Integrable (fun ω ↦ |ξ s ω| * (μ.tilted (y · ω)).real {s}) P)
    (hs : Summable fun s ↦ ∫ ω, |ξ s ω| * (μ.tilted (y · ω)).real {s} ∂P) :
    HasSum (fun s ↦ ∫ ω, ξ s ω • ∫ σ, {σ | σ r₀ = s}.indicator φ σ
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P)
      (∫ ω, ∫ σ, ξ (σ r₀) ω • φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P) := by
  have hle (s : S) (ω : Ω) : ‖ξ s ω • ∫ σ, {σ | σ r₀ = s}.indicator φ σ
      ∂Measure.pi (fun _ ↦ μ.tilted (y · ω))‖ ≤ |M| * (|ξ s ω| * (μ.tilted (y · ω)).real {s}) := by
    rw [norm_smul, norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (TauCeti.integral_norm_indicator_eval_mem_le (.of_forall hφ) r₀ {s})) (abs_nonneg _)
  have hF (s : S) : Integrable (fun ω ↦ ξ s ω • ∫ σ, {σ | σ r₀ = s}.indicator φ σ
      ∂Measure.pi (fun _ ↦ μ.tilted (y · ω))) P :=
    ((hi s).const_mul |M|).mono' ((hξ s).smul ((stronglyMeasurable_integral_pi_tilted _
      ).aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval hy)))
      (.of_forall (hle s))
  have h := hasSum_integral_of_summable_integral_norm hF <|
    (hs.mul_left |M|).of_nonneg_of_le (fun s ↦ by positivity) fun s ↦ by
      rw [← integral_const_mul]
      exact integral_mono (hF s).norm ((hi s).const_mul _) (hle s)
  convert h using 1
  refine integral_congr_ae ?_
  filter_upwards [ae_summable_of_summable_integral (fun s ↦ .of_forall fun ω ↦ by positivity) hi hs]
    with ω hω
  have hφm : AEStronglyMeasurable φ (Measure.pi fun _ ↦ μ.tilted (y · ω)) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hξω : Integrable (fun s ↦ ξ s ω) (μ.tilted (y · ω)) := by
    rw [← Measure.sum_smul_dirac (μ.tilted (y · ω))]
    exact integrable_sum_dirac (fun s ↦ measure_ne_top _ _)
      (by simpa only [measureReal_def, norm_eq_abs, mul_comm] using hω)
  exact (hφm.hasSum_integral_pi_smul_indicator_eval (.of_forall hφ) r₀ hξω).tsum_eq.symm

/-- The expected mean of a bounded function of the replicas is the sum over the values `s` of the
replica `σ r₀`. -/
theorem hasSum_integral_integral_pi_tilted_of_bounded [IsFiniteMeasure P]
    {y : S → Ω → ℝ} (hy : ∀ s, AEMeasurable (y s) P) (r₀ : R) {φ : (R → S) → F} {M : ℝ}
    (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    HasSum (fun s ↦ ∫ ω, ∫ σ, {σ | σ r₀ = s}.indicator φ σ
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P)
      (∫ ω, ∫ σ, φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P) := by
  simpa only [one_smul] using hasSum_integral_integral_pi_tilted (μ := μ) hy r₀ hφ
    (ξ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ aestronglyMeasurable_const)
    (by simpa only [abs_one, one_mul] using integrable_measureReal_tilted_singleton hy)
    (by simpa only [abs_one, one_mul] using summable_integral_measureReal_tilted_singleton hy)

end MeasureTheory
