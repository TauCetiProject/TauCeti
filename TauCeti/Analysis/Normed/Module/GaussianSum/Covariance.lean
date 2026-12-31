/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
import TauCeti.Analysis.Normed.Module.GaussianSum.WeakTwo
import TauCeti.Probability.Distributions.Gaussian.Contraction

/-!
# Gaussian covariance comparison for symmetric convex sets

Domination of the scalar covariance forms of two finite real Gaussian sums orders their
probabilities of symmetric convex Borel sets. The ambient real normed space need not be
complete or separable. Singular covariance forms and empty coefficient families are allowed.

The proof factors the smaller synthesis map through a Euclidean contraction using
`exists_contraction_of_weakTwo_le`, then applies
`ContinuousLinearMap.stdGaussian_le_preimage_of_norm_le_one`.

The comparisons over both scalar fields are in the namespace
`MeasureTheory.Measure.IsStandardGaussianLaw`: `measure_preimage_sum_smul_le_of_forall_dual` for
symmetric convex sets, `measure_lt_norm_sum_smul_le_of_forall_dual` for strict norm tails and
`mul_lawNorm_le_mul_lawNorm_of_forall_dual` for moments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  §6.1, Gaussian covariance comparison.
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
  and some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
-/

public section

noncomputable section

open ProbabilityTheory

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

end TauCeti
