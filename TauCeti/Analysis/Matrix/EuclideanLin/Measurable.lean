/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
public import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection

/-!
# Measurability of the map of a matrix field on Euclidean space

`Matrix.toEuclideanCLM` is a homeomorphism between square matrices and the continuous linear
maps of Euclidean space (`Matrix.continuous_toEuclideanCLM`,
`Matrix.continuous_toEuclideanCLM_symm`), so a field of matrices is a.e. strongly measurable
exactly when the field of their operators is (`Matrix.aestronglyMeasurable_toEuclideanCLM_iff`).

`Matrix.measurable_rangeProj` gives measurability of the column-space projector even across
changes in rank, for residuals of randomized matrix approximations.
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

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

/-- The range projector is measurable, including across changes in rank. -/
@[fun_prop]
theorem measurable_rangeProj [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (rangeProj : Matrix n m 𝕜 → Matrix n n 𝕜) := by
  borelize (EuclideanSpace 𝕜 n)
  have h : Measurable fun Y : Matrix n m 𝕜 ↦ (toEuclideanLin Y).toContinuousLinearMap :=
    ((toEuclideanLin (𝕜 := 𝕜) (m := n) (n := m)).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.continuous.measurable
  convert continuous_toEuclideanCLM_symm.measurable.comp h.starProjection_range using 1
  funext Y
  apply toEuclideanLin.injective
  simp only [← coe_toEuclideanCLM_eq_toEuclideanLin,
    Function.comp_apply, StarAlgEquiv.apply_symm_apply,
    LinearMap.coe_toContinuousLinearMap]
  exact toEuclideanLin_rangeProj Y

end Matrix
