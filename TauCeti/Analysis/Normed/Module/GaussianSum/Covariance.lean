/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
import TauCeti.Analysis.Normed.Module.GaussianSum.WeakTwo
import TauCeti.Probability.Distributions.Gaussian.Contraction
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Gaussian covariance comparison for symmetric convex sets

Domination of the scalar covariance forms of two finite real Gaussian sums orders their
probabilities of symmetric convex Borel sets, their strict norm tails, and every positive
finite moment.
The ambient real normed space need not be complete or separable. Singular covariance forms
and empty coefficient families are allowed.

The proof factors the smaller synthesis map through a Euclidean contraction using
`exists_contraction_of_weakTwo_le`, then applies
`ContinuousLinearMap.stdGaussian_le_preimage_of_norm_le_one`. Layer-cake integration yields
the moment estimate even below exponent one.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §6.1, Gaussian covariance comparison.
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
  and some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ι κ Y : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Domination of all scalar covariance forms reverses the probabilities of symmetric convex
sets for finite real Gaussian sums. It suffices that the larger synthesis map has measurable
preimage of the set; no measurable-space structure on the ambient normed space is needed. -/
theorem gaussianSum_measure_ge_of_weakTwo_le (x : ι → Y) (y : κ → Y)
    (h : ∀ f : StrongDual ℝ Y, ∑ i, |f (x i)| ^ 2 ≤ ∑ j, |f (y j)| ^ 2)
    {C : Set Y} (hC : MeasurableSet (gaussianSumCLM y ⁻¹' C)) (hCc : Convex ℝ C)
    (hneg : ∀ z ∈ C, -z ∈ C) :
    stdGaussian (EuclideanSpace ℝ κ) (gaussianSumCLM y ⁻¹' C) ≤
      stdGaussian (EuclideanSpace ℝ ι) (gaussianSumCLM x ⁻¹' C) := by
  obtain ⟨D, hD, hxy⟩ := exists_contraction_of_weakTwo_le x y h
  have heq : D.adjoint ⁻¹' (gaussianSumCLM y ⁻¹' C) = gaussianSumCLM x ⁻¹' C := by
    ext g
    simp only [Set.mem_preimage, gaussianSumCLM_apply, ← hxy]
  rw [← heq]
  exact D.adjoint.stdGaussian_le_preimage_of_norm_le_one
    (ContinuousLinearMap.adjoint.norm_map D ▸ hD) hC
    (hCc.linear_preimage (gaussianSumCLM y).toLinearMap)
    (fun z hz ↦ by simpa only [Set.mem_preimage, map_neg] using hneg _ hz)

/-- Scalar covariance domination orders the strict norm tails of finite real Gaussian sums,
including at threshold zero. -/
theorem gaussianSum_measure_lt_norm_le_of_weakTwo_le (x : ι → Y) (y : κ → Y)
    (h : ∀ f : StrongDual ℝ Y, ∑ i, |f (x i)| ^ 2 ≤ ∑ j, |f (y j)| ^ 2) (t : ℝ) :
    stdGaussian (EuclideanSpace ℝ ι) {g | t < ‖gaussianSumCLM x g‖} ≤
      stdGaussian (EuclideanSpace ℝ κ) {g | t < ‖gaussianSumCLM y g‖} := by
  have hx : MeasurableSet (gaussianSumCLM x ⁻¹' Metric.closedBall 0 t) :=
    (Metric.isClosed_closedBall.preimage (gaussianSumCLM x).continuous).measurableSet
  have hy : MeasurableSet (gaussianSumCLM y ⁻¹' Metric.closedBall 0 t) :=
    (Metric.isClosed_closedBall.preimage (gaussianSumCLM y).continuous).measurableSet
  have hc := gaussianSum_measure_ge_of_weakTwo_le x y h hy (convex_closedBall (0 : Y) t)
    (fun z hz ↦ by simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hz)
  have hcomp := tsub_le_tsub_left hc (1 : ℝ≥0∞)
  rw [← prob_compl_eq_one_sub hx, ← prob_compl_eq_one_sub hy] at hcomp
  simpa only [Set.preimage, Set.compl_ofPred, Metric.mem_closedBall,
    dist_zero_right, not_le] using hcomp

/-- Domination of all scalar covariance forms decreases every finite moment of a real
Gaussian sum, including moments below one. At exponent zero both sides vanish by convention. -/
theorem eLpNorm_gaussianSum_le_of_weakTwo_le (x : ι → Y) (y : κ → Y)
    (h : ∀ f : StrongDual ℝ Y, ∑ i, |f (x i)| ^ 2 ≤ ∑ j, |f (y j)| ^ 2)
    {p : ℝ≥0∞} (hptop : p ≠ ∞) :
    eLpNorm (gaussianSumCLM x) p (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm (gaussianSumCLM y) p (stdGaussian (EuclideanSpace ℝ κ)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [eLpNorm_exponent_zero (gaussianSumCLM x).continuous.aestronglyMeasurable,
      eLpNorm_exponent_zero (gaussianSumCLM y).continuous.aestronglyMeasurable]
  have hx := (gaussianSumCLM x).continuous.aestronglyMeasurable
    (μ := stdGaussian (EuclideanSpace ℝ ι))
  have hy := (gaussianSumCLM y).continuous.aestronglyMeasurable
    (μ := stdGaussian (EuclideanSpace ℝ κ))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hx,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hy]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    ENNReal.toReal_nonneg]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall
      fun _ ↦ norm_nonneg _) hx.norm.aemeasurable (ENNReal.toReal_pos hp hptop),
    lintegral_rpow_eq_lintegral_meas_lt_mul _ (Filter.Eventually.of_forall
      fun _ ↦ norm_nonneg _) hy.norm.aemeasurable (ENNReal.toReal_pos hp hptop)]
  exact mul_le_mul' le_rfl (lintegral_mono fun t ↦ mul_le_mul'
    (gaussianSum_measure_lt_norm_le_of_weakTwo_le x y h t) le_rfl)

end TauCeti
