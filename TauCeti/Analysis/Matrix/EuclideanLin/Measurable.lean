/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Measurability of the map of a matrix field on Euclidean space

`Matrix.toEuclideanCLM` is a homeomorphism between square matrices and the continuous linear
maps of Euclidean space (`Matrix.continuous_toEuclideanCLM`,
`Matrix.continuous_toEuclideanCLM_symm`), so a field of matrices is a.e. strongly measurable
exactly when the field of their operators is (`Matrix.aestronglyMeasurable_toEuclideanCLM_iff`).
Applying a measurable field of rectangular matrices to a measurable field of vectors of Euclidean
space gives a measurable field (`Measurable.toEuclideanLin_apply`).
-/

public section

namespace Matrix

open MeasureTheory

/-- A field of matrices is a.e. strongly measurable exactly when the field of the operators they
define on Euclidean space is. -/
theorem aestronglyMeasurable_toEuclideanCLM_iff {𝕜 ι X : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace X] {μ : Measure X} {a : X → Matrix ι ι 𝕜} :
    AEStronglyMeasurable (fun x => toEuclideanCLM (n := ι) (𝕜 := 𝕜) (a x)) μ ↔
      AEStronglyMeasurable a μ :=
  ⟨fun h => by
    simpa only [StarAlgEquiv.symm_apply_apply] using
      continuous_toEuclideanCLM_symm.comp_aestronglyMeasurable h,
    fun h => continuous_toEuclideanCLM.comp_aestronglyMeasurable h⟩

/-- A measurable field of matrices applied to a measurable field of vectors of Euclidean space is
measurable. -/
theorem _root_.Measurable.toEuclideanLin_apply {𝕜 ι κ X : Type*} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜]
    [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    {A : X → Matrix κ ι 𝕜} {v : X → EuclideanSpace 𝕜 ι}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable fun x ↦ (A x).toEuclideanLin (v x) := by
  simp only [Matrix.toLpLin_apply]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k ↦ ?_)
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun i _ ↦
    hA.eval_matrix.mul ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hv))

end Matrix
