/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.MeasureMap.Derivative
import TauCeti.Analysis.BoundedVariation.Weighted.Gaussian.Cone

/-!
# The Laplacian of the measure map of the canonical Gaussian model clusters

The cells `Ω^m_i` of the canonical model cluster are cones, so every coordinate
`Ψ_i(x) = γ(x + Ω^m_i)` of the measure map (`TauCeti.modelMeasureMap`) satisfies
`Δ f(x) = −D f(x) x` (`TauCeti.laplacian_measureReal_stdGaussian_vadd_of_smul_eq`). Hence
`ΔΨ(x) = −DΨ(x) x` (`TauCeti.laplacian_modelMeasureMap`).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory ProbabilityTheory
open scoped ContDiff Pointwise

namespace TauCeti

variable {q : ℕ}

/-- **The Laplacian of the measure map**: `ΔΨ(x) = −DΨ(x) x`. -/
theorem laplacian_modelMeasureMap (x : simplexTangent (Fin q)) :
    Δ (modelMeasureMap q) x = -fderiv ℝ (modelMeasureMap q) x x := by
  ext i
  let p : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hΨ := contDiff_modelMeasureMap q
  have hcoord : (p ∘ modelMeasureMap q) = fun y : simplexTangent (Fin q) =>
      (stdGaussian (simplexTangent (Fin q))).real (y +ᵥ modelCell q i) := by
    funext y
    simp only [Function.comp_apply, p, PiLp.proj_apply]
    rw [modelMeasureMap_apply, translatedModelCell_eq_vadd, measureReal_def]
  have hcell : NullMeasurableSet (modelCell q i) :=
    translatedModelCell_zero i ▸ (isOpen_translatedModelCell 0 i).measurableSet.nullMeasurableSet
  have h := laplacian_measureReal_stdGaussian_vadd_of_smul_eq hcell
    (fun c hc => smul_modelCell hc i) x
  rw [← hcoord, (hΨ.of_le (by simp)).contDiffAt.laplacian_CLM_comp_left,
    p.fderiv_comp_left (hΨ.differentiable (by simp) x)] at h
  exact h

end TauCeti
