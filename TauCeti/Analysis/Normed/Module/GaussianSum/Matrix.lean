/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Covariance
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Matrix bounds for real Gaussian sums

Applying a rectangular real matrix to a finite family of vectors increases every positive
finite Gaussian moment by at most the Euclidean operator norm of the matrix. The vectors may
belong to an incomplete real normed space, and either index type may be empty.

The estimate follows from Gaussian covariance domination, tested on the matrix applied to
the scalar evaluations of the original family. It therefore includes exponents below one,
where a triangle-inequality argument would not apply.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, Gaussian matrix comparison.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti
open scoped Matrix.Norms.L2Operator ENNReal

namespace Matrix

variable {ι κ Y : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A rectangular real matrix acts on the coefficients of a Gaussian sum with norm at most
its Euclidean operator norm, for every finite moment exponent, including exponents below one.
At exponent zero both sides vanish by convention. -/
theorem eLpNorm_gaussianSum_le (A : Matrix ι κ ℝ) (y : κ → Y)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm (gaussianSumCLM (fun i ↦ ∑ j, A i j • y j)) p
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal ‖A‖ * eLpNorm (gaussianSumCLM y) p
        (stdGaussian (EuclideanSpace ℝ κ)) := by
  have hcov (f : StrongDual ℝ Y) :
      ∑ i, |f (∑ j, A i j • y j)| ^ 2 ≤ ∑ j, |f (‖A‖ • y j)| ^ 2 := by
    have h := A.sum_norm_sq_mulVec_le (fun j ↦ f (y j))
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, mul_pow, abs_of_nonneg (norm_nonneg A),
      ← Finset.mul_sum] using h
  have hscale : gaussianSumCLM (fun j ↦ ‖A‖ • y j) = ‖A‖ • gaussianSumCLM y := by
    ext g
    simp only [FunLike.coe_smul, Pi.smul_apply, gaussianSumCLM_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  calc
    _ ≤ eLpNorm (gaussianSumCLM (fun j ↦ ‖A‖ • y j)) p
        (stdGaussian (EuclideanSpace ℝ κ)) :=
      eLpNorm_gaussianSum_le_of_weakTwo_le _ _ hcov hp
    _ = _ := by
      rw [hscale]
      simpa only [FunLike.coe_smul, ← ofReal_norm, Real.norm_of_nonneg
        (norm_nonneg A)] using
        eLpNorm_const_smul ‖A‖ (gaussianSumCLM y) p (stdGaussian (EuclideanSpace ℝ κ))

end Matrix
