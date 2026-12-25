/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation

/-!
# Continuous dependence of `i∂∂bar u` on `u`

Let `X` be a complex manifold modelled on a finite-dimensional space `E`. This file shows that
the coordinate expression of the real (1,1)-form `i∂∂bar u` (`TauCeti.ddbarForm`) depends
jointly continuously on the `C²` function `u`, for the weak Whitney topology, and on the point
of the chart target: it is a continuous function of the second derivative of the coordinate
expression of `u`, which depends jointly continuously on `u` and the point.

## Main results

* `TauCeti.continuousOn_inChartAt_ddbarForm`: joint continuity of `i∂∂bar u` in `u` and the point.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- The coordinate expression of `i∂∂bar u` depends jointly continuously on the `C²` function `u`,
for the weak Whitney topology, and on the point of the chart target. -/
theorem continuousOn_inChartAt_ddbarForm (x₀ : X) :
    ContinuousOn (fun q : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ × E ↦ (ddbarForm E q.1).inChartAt x₀ q.2)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  have : IsManifold 𝓘(ℂ, E) 2 X := IsManifold.of_le (n := ∞) (by simp)
  set T := (extChartAt 𝓘(ℝ, E) x₀).target with hT
  have hTo : IsOpen T := isOpen_extChartAt_target x₀
  -- `i∂∂bar u` is a continuous function `L` of the second iterated derivative.
  let L : (E [×2]→L[ℝ] ℝ) → E [⋀^Fin 2]→L[ℝ] ℝ := fun A ↦
    ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
      (ContinuousLinearMap.imLeviFormL E (continuousMultilinearCurryFin2 ℝ E ℝ A))
  have hL : Continuous L :=
    (ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ).continuous.comp
      ((ContinuousLinearMap.imLeviFormL E).continuous.comp
        (continuousMultilinearCurryFin2 ℝ E ℝ).continuous)
  have hLeq (u : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯) {z : E} (hz : z ∈ T) :
      (ddbarForm E u).inChartAt x₀ z =
        L (iteratedFDerivWithin ℝ 2 (u ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) T z) := by
    have he : (u ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) = u ∘ (chartAt E x₀).symm := by
      ext
      simp
    simp only [L]
    rw [inChartAt_ddbarForm x₀ (by simpa [hT] using hz) (u.contMDiff _),
      iteratedFDerivWithin_of_isOpen 2 hTo hz, he,
      continuousMultilinearCurryFin2_iteratedFDeriv_two, imLeviFormCLM_def]
  rintro ⟨u₀, z₀⟩ ⟨-, hz₀⟩
  have h := ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt (f₀ := u₀)
    (y := u₀ ((extChartAt 𝓘(ℝ, E) x₀).symm z₀)) hz₀ (by simp) (m := 2) le_rfl
  have h' := (hL.tendsto _).comp h
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h'
  rw [hLeq u₀ hz₀]
  refine h'.congr' ?_
  filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with q hq
  exact (hLeq q.1 hq.2).symm

end TauCeti
