/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Module.GaussianSum.WeakTwo
import TauCeti.Probability.Distributions.Gaussian.Defect
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian covariance domination

Domination of the scalar covariance forms of two finite real Gaussian sums orders their
probabilities of symmetric convex Borel sets. Consequently their strict norm tails and all
positive finite moment norms are ordered, including exponents below one. The ambient normed
space need not be complete or separable.

The coefficient-space result says that a linear contraction increases the Gaussian mass of
symmetric convex sets. It applies also to singular contractions and empty coefficient families.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §6.1, pp. 14–16.
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
  and some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A linear contraction increases the standard Gaussian probability of every symmetric
convex Borel set. The contraction may be rectangular or singular. -/
theorem measure_le_preimage_stdGaussian (D : F →L[ℝ] E) (hD : ‖D‖ ≤ 1)
    {C : Set E} (hC : MeasurableSet C) (hCc : Convex ℝ C)
    (hneg : ∀ x ∈ C, -x ∈ C) :
    stdGaussian E C ≤ stdGaussian F (D ⁻¹' C) := by
  let ν := (stdGaussian F).map D
  have hν : ∫ x, x ∂ν = 0 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa using D.integral_comp_comm (IsGaussian.integrable_fun_id (μ := stdGaussian F))
  have : ν.IsNegInvariant := ⟨IsGaussian.map_neg_eq_self ν hν⟩
  have hPL ⦃θ : ℝ⦄ (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : ν.HasPrekopaLeindler θ :=
    Measure.HasPrekopaLeindler.map
      (TauCeti.Probability.hasPrekopaLeindler_stdGaussian F hθ₀ hθ₁) D
      ⟨by fun_prop, rfl⟩ (by intros; simp)
  let S : E →L[ℝ] E := CFC.sqrt (1 - D ∘L D.adjoint)
  let T : F × E →L[ℝ] E := D.comp (.fst ℝ F E) + S.comp (.snd ℝ F E)
  calc
    stdGaussian E C = ((stdGaussian F).prod (stdGaussian E)) (T ⁻¹' C) := by
      nth_rw 1 [← D.map_add_defect_stdGaussian hD]
      rw [Measure.map_apply (by fun_prop) hC]
    _ = ∫⁻ z, stdGaussian F ((fun g ↦ D g + S z) ⁻¹' C) ∂stdGaussian E :=
      Measure.prod_apply_symm (hC.preimage (by fun_prop))
    _ ≤ ∫⁻ _ : E, stdGaussian F (D ⁻¹' C) ∂stdGaussian E := by
      apply lintegral_mono
      intro z
      have h := hCc.measure_preimage_add_le hPL hC hneg (S z)
      have hshift : MeasurableSet ((fun v : E ↦ S z + v) ⁻¹' C) :=
        hC.preimage (by fun_prop)
      dsimp only [ν] at h
      rw [Measure.map_apply D.measurable hshift,
        Measure.map_apply D.measurable hC] at h
      simpa only [Set.preimage_preimage, Function.comp_def, add_comm] using h
    _ = stdGaussian F (D ⁻¹' C) := by simp

end ContinuousLinearMap

namespace TauCeti

variable {ι κ Y : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Scalar covariance domination orders symmetric convex set probabilities of finite real
Gaussian sums, with the larger covariance giving the smaller probability. -/
theorem measure_gaussianSum_mem_le_of_weakTwo_le [MeasurableSpace Y] [BorelSpace Y]
    (x : ι → Y) (y : κ → Y)
    (h : ∀ f : StrongDual ℝ Y, ∑ i, |f (x i)| ^ 2 ≤ ∑ j, |f (y j)| ^ 2)
    {C : Set Y} (hC : MeasurableSet C) (hCc : Convex ℝ C)
    (hneg : ∀ v ∈ C, -v ∈ C) :
    stdGaussian (EuclideanSpace ℝ κ) {g | (∑ j, g j • y j) ∈ C} ≤
      stdGaussian (EuclideanSpace ℝ ι) {g | (∑ i, g i • x i) ∈ C} := by
  obtain ⟨D, hD, hxy⟩ := exists_contraction_of_weakTwo_le x y h
  have hpre : MeasurableSet ((gaussianSumCLM y) ⁻¹' C) := hC.preimage (by fun_prop)
  have hcpre := hCc.linear_preimage (gaussianSumCLM y).toLinearMap
  have hnpre : ∀ v ∈ (gaussianSumCLM y) ⁻¹' C, -v ∈ (gaussianSumCLM y) ⁻¹' C := by
    intro v hv
    simpa only [Set.mem_preimage, map_neg] using hneg _ hv
  simpa only [Set.preimage, Set.mem_ofPred_eq, gaussianSumCLM_apply, ← hxy] using
    D.adjoint.measure_le_preimage_stdGaussian
      ((ContinuousLinearMap.adjoint.norm_map D).trans_le hD) hpre hcpre hnpre

/-- Scalar covariance domination orders every strict norm tail of finite real Gaussian sums. -/
theorem measure_lt_norm_gaussianSum_le_of_weakTwo_le (x : ι → Y) (y : κ → Y)
    (h : ∀ f : StrongDual ℝ Y, ∑ i, |f (x i)| ^ 2 ≤ ∑ j, |f (y j)| ^ 2) (t : ℝ) :
    stdGaussian (EuclideanSpace ℝ ι) {g | t < ‖∑ i, g i • x i‖} ≤
      stdGaussian (EuclideanSpace ℝ κ) {g | t < ‖∑ j, g j • y j‖} := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hC := measure_gaussianSum_mem_le_of_weakTwo_le x y h
    (C := Metric.closedBall 0 t) Metric.isClosed_closedBall.measurableSet (convex_closedBall 0 t)
    (fun v hv ↦ by simpa using hv)
  have hx : MeasurableSet {g : EuclideanSpace ℝ ι | (∑ i, g i • x i) ∈
      Metric.closedBall 0 t} := by
    simpa only [Set.preimage, ← gaussianSumCLM_apply] using
      Metric.isClosed_closedBall.measurableSet.preimage (gaussianSumCLM x).measurable
  have hy : MeasurableSet {g : EuclideanSpace ℝ κ | (∑ j, g j • y j) ∈
      Metric.closedBall 0 t} := by
    simpa only [Set.preimage, ← gaussianSumCLM_apply] using
      Metric.isClosed_closedBall.measurableSet.preimage (gaussianSumCLM y).measurable
  have hcompl := tsub_le_tsub_left hC 1
  rw [← prob_compl_eq_one_sub hx, ← prob_compl_eq_one_sub hy] at hcompl
  simpa only [Set.compl_ofPred, Metric.mem_closedBall, dist_zero_right, not_le] using hcompl

/-- Scalar covariance domination decreases every positive finite moment norm of a finite
real Gaussian sum, also in an incomplete normed target and at exponents below one. -/
theorem eLpNorm_gaussianSum_le_of_weakTwo_le (x : ι → Y) (y : κ → Y)
    (h : ∀ f : StrongDual ℝ Y, ∑ i, |f (x i)| ^ 2 ≤ ∑ j, |f (y j)| ^ 2)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm (fun g : EuclideanSpace ℝ ι ↦ ∑ i, g i • x i) p
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm (fun g : EuclideanSpace ℝ κ ↦ ∑ j, g j • y j) p
        (stdGaussian (EuclideanSpace ℝ κ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (memLp_gaussianSum x p hp).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (memLp_gaussianSum y p hp).aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (.of_forall fun _ ↦ norm_nonneg _)
      (memLp_gaussianSum x p hp).aestronglyMeasurable.norm.aemeasurable (ENNReal.toReal_pos hp₀ hp),
    lintegral_rpow_eq_lintegral_meas_lt_mul _ (.of_forall fun _ ↦ norm_nonneg _)
      (memLp_gaussianSum y p hp).aestronglyMeasurable.norm.aemeasurable (ENNReal.toReal_pos hp₀ hp)]
  gcongr with t
  exact measure_lt_norm_gaussianSum_le_of_weakTwo_le x y h t

end TauCeti
