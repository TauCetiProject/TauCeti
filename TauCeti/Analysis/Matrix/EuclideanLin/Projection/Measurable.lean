/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection

/-!
# Measurability of the column-space projector

`Matrix.measurable_rangeProj` gives measurability of the column-space projector even across
changes in rank, for residuals of randomized matrix approximations.
-/

public section

namespace Matrix

open MeasureTheory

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
