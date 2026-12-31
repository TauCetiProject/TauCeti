/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.PointwiseRegularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Regularity of differential forms at a point: the model space and finite sums

Two statements about smooth forms from `TauCeti.Geometry.Manifold.DifferentialForm.Regularity` have
versions at a single point, which need regularity only there.

## Main results

* `TauCeti.RoughForm.isContMDiffAt_modelSpace_iff`: over the model space, a form is `C^n` at a point
  as a section exactly when it is so as a function into the space of alternating maps. This is the
  pointwise version of `TauCeti.isSmoothForm_modelSpace_iff`.
* `TauCeti.mextDeriv_sum_apply`: at a point where finitely many forms are differentiable, the
  exterior derivative of their sum is the sum of their exterior derivatives. This is the pointwise
  version of `TauCeti.mextDeriv_sum`.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Over the model space, a form is `C^n` at a point as a section exactly when it is `C^n` there as
a function into the space of alternating maps. -/
theorem RoughForm.isContMDiffAt_modelSpace_iff {n : ℕ∞ω} {φ : RoughForm 𝓘(ℝ, E) E F k} {x : E} :
    φ.IsContMDiffAt n x ↔ ContDiffAt ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F) n φ x := by
  refine ⟨fun h ↦ contDiffWithinAt_univ.1
    (contDiffWithinAt_of_contMDiffWithinAt_modelSpace h.contMDiffWithinAt), fun h ↦ ?_⟩
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  rw [inChartAt_modelSpace, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
  exact ContDiffAt.contDiffWithinAt h

/-- The coordinate expression of a finite sum of forms is the sum of the coordinate expressions. -/
@[simp]
theorem RoughForm.inChartAt_sum {ι : Type*} (φ : ι → RoughForm I M F k) (s : Finset ι) (x₀ : M) :
    (∑ i ∈ s, φ i).inChartAt x₀ = ∑ i ∈ s, (φ i).inChartAt x₀ :=
  map_sum (AddMonoidHom.mk' (fun φ : RoughForm I M F k ↦ φ.inChartAt x₀) (inChartAt_add · · x₀)) φ s

/-- At a point where the coordinate expressions of finitely many forms are differentiable, the
exterior derivative of the sum is the sum of the exterior derivatives. -/
theorem mextDeriv_sum_apply {ι : Type*} {φ : ι → RoughForm I M F k} {s : Finset ι} {x : M}
    (hφ : ∀ i ∈ s,
      DifferentiableWithinAt ℝ ((φ i).inChartAt x) (range I) (extChartAt I x x)) :
    mextDeriv (∑ i ∈ s, φ i) x = ∑ i ∈ s, mextDeriv (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs := fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mextDeriv_add (hφ i (by simp)) ?_, ih hs]
    rw [RoughForm.inChartAt_sum]
    exact DifferentiableWithinAt.sum hs

end TauCeti
