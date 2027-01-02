/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The covariance matrix of a linear image

The covariance matrix of the image of a law `μ` with finite second moment under a matrix `A` is
`A * covMatrix μ * Aᵀ` (`MeasureTheory.MemLp.covMatrix_map_toEuclideanLin`);
`MeasureTheory.MemLp.covMatrix_map_toEuclideanLin_comp` is the same identity for a random vector.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

open TauCeti

namespace MeasureTheory.MemLp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **The covariance matrix of a linear image.** For a finite measure `μ` on Euclidean space with
finite second moment and a real matrix `A`, the image of `μ` under `A` has covariance matrix
`A * covMatrix μ * Aᵀ`. -/
theorem covMatrix_map_toEuclideanLin {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix κ ι ℝ) :
    covMatrix (μ.map A.toEuclideanLin) = A * covMatrix μ * Aᵀ := by
  -- a coordinate of `A z` is the inner product of `z` with a row of `A`
  have hrow (k : κ) (z : EuclideanSpace ℝ ι) :
      A.toEuclideanLin z k = ⟪WithLp.toLp 2 (A k), z⟫ := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hA : Measurable A.toEuclideanLin := measurable_const.toEuclideanLin_apply measurable_id
  ext k l
  rw [covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop) hA.aemeasurable]
  simp_rw [hrow]
  rw [covariance_inner_eq_inner_covMatrix μ hμ, ← hrow k]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    Matrix.mul_apply (M := A * covMatrix μ), Matrix.transpose_apply]

/-- For a square-integrable random vector `X` on a finite measure space and a real matrix `A`, the
law of `ω ↦ A (X ω)` has covariance matrix `A * covMatrix (P.map X) * Aᵀ`. -/
theorem covMatrix_map_toEuclideanLin_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (A : Matrix κ ι ℝ) :
    covMatrix (P.map fun ω ↦ A.toEuclideanLin (X ω)) = A * covMatrix (P.map X) * Aᵀ := by
  have hA : Measurable A.toEuclideanLin := measurable_const.toEuclideanLin_apply measurable_id
  rw [← covMatrix_map_toEuclideanLin hX.id_map,
    AEMeasurable.map_map_of_aemeasurable hA.aemeasurable hX.aestronglyMeasurable.aemeasurable,
    Function.comp_def]

end MeasureTheory.MemLp
