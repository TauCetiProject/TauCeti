/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import TauCeti.Topology.Algebra.Module.Equiv.Prod
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import Mathlib.Tactic.Module

/-!
# Midpoint and difference coordinates

Passing from two points to their midpoint and signed difference preserves the product
of a translation-invariant measure with itself. This separates the relative
coordinate in a pair interaction and gives the change of variables from kernels to Weyl symbols.
-/

public section
noncomputable section

open MeasureTheory

namespace TauCeti.MeasureTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

/-- Send an ordered pair of points to its midpoint and signed difference. -/
def midpointDifferenceEquiv : (E × E) ≃L[ℝ] (E × E) :=
  (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E).prodSliceCoords).symm.trans
    (ContinuousLinearEquiv.prodComm ℝ E E)

@[simp] theorem midpointDifferenceEquiv_apply (x : E × E) :
    midpointDifferenceEquiv x = ((2 : ℝ)⁻¹ • (x.1 + x.2), x.1 - x.2) := by
  simp [midpointDifferenceEquiv]
  module

@[simp] theorem midpointDifferenceEquiv_symm_apply (z : E × E) :
    midpointDifferenceEquiv.symm z = (z.1 + (2 : ℝ)⁻¹ • z.2, z.1 - (2 : ℝ)⁻¹ • z.2) := by
  simp [midpointDifferenceEquiv]
  module

variable [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]
  (μ : Measure E) [μ.IsAddRightInvariant]

/-- Recovering the points `(q + r/2, q - r/2)` from `(q,r)` preserves product measure. -/
theorem measurePreserving_midpointDifferenceEquiv_symm :
    MeasurePreserving (midpointDifferenceEquiv (E := E)).symm (μ.prod μ) (μ.prod μ) := by
  by_cases hμ : SFinite μ
  · have h := measurePreserving_add_comp_prod μ μ (measurable_const_smul (-(2 : ℝ)⁻¹))
    convert (measurePreserving_add_prod μ μ).comp (Measure.measurePreserving_swap.comp h) using 1
    funext z
    simp [sub_eq_add_neg]
    module
  rw [Measure.prod_eq_zero_of_not_sfinite hμ]
  have hs : Measurable (fun z : E × E ↦ midpointDifferenceEquiv.symm z) := by
    simp only [midpointDifferenceEquiv_symm_apply, sub_eq_add_neg, ← neg_smul]
    fun_prop
  exact ⟨hs, by simp⟩

/-- Passing from `(s,t)` to `((s+t)/2, s-t)` preserves product measure. -/
theorem measurePreserving_midpointDifferenceEquiv :
    MeasurePreserving (midpointDifferenceEquiv (E := E)) (μ.prod μ) (μ.prod μ) := by
  have hm := measurePreserving_midpointDifferenceEquiv_symm μ
  have : MeasurableNeg E :=
    ⟨by simpa using (measurable_const_smul (-1 : ℝ) (α := E))⟩
  have hf : Measurable (fun x : E × E ↦ midpointDifferenceEquiv x) := by
    simp only [midpointDifferenceEquiv_apply]
    fun_prop
  exact hm.symm
    { toEquiv := midpointDifferenceEquiv.symm.toEquiv
      measurable_toFun := hm.measurable
      measurable_invFun := hf }

end TauCeti.MeasureTheory
