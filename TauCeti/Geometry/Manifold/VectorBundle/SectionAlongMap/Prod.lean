/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Coordinates of tangent sections along product maps

In the canonical product trivialization, the coordinate reading of a pair of
tangent sections is the pair of their coordinate readings. For maps continuous
within a parameter set, the equality holds near the parameter within that set.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Manifold Set
open scoped Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F H G M N X : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {γ : X → M} {δ : X → N} {t : X}
  {V : ∀ r, TangentSpace I (γ r)} {W : ∀ r, TangentSpace J (δ r)}

/-- A product of tangent sections has the pair of factor coordinates on the chart domain. -/
theorem sectionCoord_prod_apply {r : X}
    (hr : (γ r, δ r) ∈ (chartAt (ModelProd H G) (γ t, δ t)).source) :
    sectionCoord 𝕜 (F := E × F) (fun v ↦ (γ v, δ v))
      (fun v ↦ (tangentSpaceProdEquiv (γ v, δ v)).symm (V v, W v)) (γ t, δ t) r =
      (sectionCoord 𝕜 (F := E) γ V (γ t) r, sectionCoord 𝕜 (F := F) δ W (δ t) r) := by
  simp only [sectionCoord_apply]
  rw [continuousLinearMapAt_trivializationAt_prod hr, ContinuousLinearEquiv.apply_symm_apply]

/-- For base maps continuous within `s` at `t`, the product coordinate reading agrees with
the factor readings near `t` within `s`. -/
theorem sectionCoord_prod_eventuallyEq [TopologicalSpace X] {s : Set X}
    (hγ : ContinuousWithinAt γ s t) (hδ : ContinuousWithinAt δ s t) :
    sectionCoord 𝕜 (F := E × F) (fun r ↦ (γ r, δ r))
      (fun r ↦ (tangentSpaceProdEquiv (γ r, δ r)).symm (V r, W r)) (γ t, δ t)
      =ᶠ[𝓝[s] t]
      fun r ↦ (sectionCoord 𝕜 (F := E) γ V (γ t) r, sectionCoord 𝕜 (F := F) δ W (δ t) r) := by
  have hq := (hγ.prodMk hδ).preimage_mem_nhdsWithin
    ((chartAt (ModelProd H G) (γ t, δ t)).open_source.mem_nhds (mem_chart_source _ _))
  filter_upwards [hq] with r hr
  exact sectionCoord_prod_apply hr

end TauCeti.Manifold
