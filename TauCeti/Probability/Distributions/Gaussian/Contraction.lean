/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Defect
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian contraction on symmetric convex sets

A contraction between finite-dimensional real inner product spaces increases the standard
Gaussian mass of a symmetric convex Borel set. Adding an independent defect Gaussian recovers
the standard law; the central-slice form of Anderson's inequality then bounds each conditional
probability. Rectangular and singular contractions, including zero-dimensional spaces, are
allowed. This is the coefficient-space comparison underlying Gaussian covariance domination.

## References

* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
  and some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
* G. Pisier, *Factorization of Linear Operators and Geometry of Banach Spaces*,
  §3, Lemma 3.5, for the defect-Gaussian completion used here.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A Euclidean contraction increases the probability of every symmetric convex Borel set
under standard Gaussian measure. The contraction may be rectangular or singular. -/
theorem stdGaussian_le_preimage_of_norm_le_one (D : F →L[ℝ] E) (hD : ‖D‖ ≤ 1)
    {C : Set E} (hC : MeasurableSet C) (hCc : Convex ℝ C)
    (hneg : ∀ x ∈ C, -x ∈ C) :
    stdGaussian E C ≤ stdGaussian F (D ⁻¹' C) := by
  have : (stdGaussian F).IsNegInvariant :=
    ⟨IsGaussian.map_neg_eq_self _ (by simp)⟩
  let S : E →L[ℝ] E := CFC.sqrt (1 - D ∘L D.adjoint)
  let T : F × E →L[ℝ] E := D.comp (.fst ℝ F E) + S.comp (.snd ℝ F E)
  let R : E × F →L[ℝ] E := S.comp (.fst ℝ E F) + D.comp (.snd ℝ E F)
  have hT : ((stdGaussian F).prod (stdGaussian E)).map T = stdGaussian E :=
    D.map_add_defect_stdGaussian hD
  have hs : MeasurableSet (R ⁻¹' C) := hC.preimage R.continuous.measurable
  have hc : Convex ℝ (R ⁻¹' C) := hCc.linear_preimage R.toLinearMap
  have hslice (z : E) :
      stdGaussian F (Prod.mk z ⁻¹' (R ⁻¹' C)) ≤ stdGaussian F (D ⁻¹' C) := by
    have h := hc.measure_preimage_prodMk_le_measure_preimage_prodMk_zero
      (fun _ h₀ h₁ ↦ TauCeti.Probability.hasPrekopaLeindler_stdGaussian F h₀ h₁)
      hs (fun p hp ↦ by simpa only [Set.mem_preimage, map_neg] using hneg (R p) hp) z
    simpa [R, Set.preimage] using h
  calc
    stdGaussian E C = ((stdGaussian F).prod (stdGaussian E)) (T ⁻¹' C) := by
      exact (congrArg (fun μ : Measure E ↦ μ C) hT).symm.trans
        (Measure.map_apply T.continuous.measurable hC)
    _ = ∫⁻ z, stdGaussian F (Prod.mk z ⁻¹' (R ⁻¹' C)) ∂stdGaussian E := by
      rw [Measure.prod_apply_symm (hC.preimage T.continuous.measurable)]
      congr 1
      funext z
      congr 1
      ext g
      simp [T, R, add_comm]
    _ ≤ ∫⁻ _ : E, stdGaussian F (D ⁻¹' C) ∂stdGaussian E :=
      lintegral_mono hslice
    _ = stdGaussian F (D ⁻¹' C) := by simp

end ContinuousLinearMap
