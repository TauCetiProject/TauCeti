/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Density
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep

/-!
# Chart domains of a finite bundle atlas and the dual-density bundle

Let `A` be a finite bundle atlas of a vector bundle `V → M` over a manifold modelled on a real
normed space `E` without boundary. The distributional sections of `V` are read in the charts
`TauCeti.baseSetChart` of the dual-density bundle `V →L |Λ|`: the preferred chart restricted to
the base set of the preferred trivialization of `V →L |Λ|`. That base set is the base set of the
preferred trivialization of `V` inside the preferred chart source, so the domain of chart `i` of
`A` lies in the source of `baseSetChart` at the centre of chart `i`
(`TauCeti.FiniteBundleAtlas.dom_subset_baseSetChart_source`). The image lies in the center
chart target (`TauCeti.FiniteBundleAtlas.image_dualDensityCenterChart_dom`), where the two chart
inverses agree (`TauCeti.FiniteBundleAtlas.dualDensityCenterChart_symm_apply`).
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti.FiniteBundleAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

/-- The domain of chart `i` of `A` lies in the source of the chart `baseSetChart` of the
dual-density bundle at the centre of chart `i`. -/
theorem dom_subset_baseSetChart_source (i : Fin A.n) :
    A.dom i ⊆ (baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)).source := fun x hx ↦ by
  rw [baseSetChart_source, hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
    Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet]
  exact ⟨A.dom_subset_chart_source i hx, A.dom_subset_baseSet i hx,
    A.dom_subset_chart_source i hx⟩


/-- The preferred base-set chart of the dual-density bundle at the center of atlas chart `i`. -/
noncomputable abbrev dualDensityCenterChart (i : Fin A.n) : OpenPartialHomeomorph M E :=
  baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)

/-- The center chart has the same values as the preferred extended chart. -/
theorem dualDensityCenterChart_apply (i : Fin A.n) (x : M) :
    A.dualDensityCenterChart i x = extChartAt 𝓘(ℝ, E) (A.center i) x :=
  congrFun (coe_baseSetChart (F := F →L[ℝ] ℝ) (I := 𝓘(ℝ, E))
    (fun y ↦ V y →L[ℝ] DensityBundle 𝓘(ℝ, E) M y) (A.center i)) x

/-- The dual-density center chart sends the atlas domain to the atlas image, which lies in the
target of the center chart. -/
theorem image_dualDensityCenterChart_dom (i : Fin A.n) :
    A.dualDensityCenterChart i '' A.dom i = A.image i ∧
      (A.image i : Set E) ⊆ (A.dualDensityCenterChart i).target := by
  have himage : A.dualDensityCenterChart i '' A.dom i = A.image i := by
    rw [← A.image_extChartAt_center (𝕜 := ℝ)]
    exact image_congr fun x _ ↦ A.dualDensityCenterChart_apply i x
  exact ⟨himage, himage ▸ image_subset_iff.2 fun _ hx ↦
    (A.dualDensityCenterChart i).map_source (A.dom_subset_baseSetChart_source i hx)⟩

/-- The inverse of the dual-density center chart agrees with the atlas chart inverse on the
center chart target. -/
theorem dualDensityCenterChart_symm_apply (i : Fin A.n) {y : E}
    (hy : y ∈ (A.dualDensityCenterChart i).target) :
    (A.dualDensityCenterChart i).symm y = (A.chart i).symm y := by
  have hx := (A.dualDensityCenterChart i).map_target hy
  rw [dualDensityCenterChart, baseSetChart_source] at hx
  have hsrc : (A.dualDensityCenterChart i).symm y ∈
      (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
    rw [extChartAt_source]
    exact hx.1
  calc
    _ = (extChartAt 𝓘(ℝ, E) (A.center i)).symm
        (extChartAt 𝓘(ℝ, E) (A.center i) ((A.dualDensityCenterChart i).symm y)) :=
      ((extChartAt 𝓘(ℝ, E) (A.center i)).left_inv hsrc).symm
    _ = _ := congrArg _ (extChartAt_baseSetChart_symm _ _ hy)

end TauCeti.FiniteBundleAtlas
