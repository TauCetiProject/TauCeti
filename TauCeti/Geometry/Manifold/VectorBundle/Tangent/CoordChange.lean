/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Tangent vectors with constant coordinates in a chart

Fix a point `x₀` of a manifold `M` and a vector `u` of the model space `E`. Near `x₀`, the tangent
vector at `x` whose coordinates in the chart at `x₀` are `u` is `tangentCoordChange I x₀ x x u`,
read in the chart at `x`. These tangent vectors converge to `u` at `x₀` in the tangent bundle
(`TangentBundle.tendsto_mk_tangentCoordChange`): in the canonical trivialization at `x₀` their
fibre coordinates are eventually constant, equal to `u`.

On the sources of the charts at `x` and `y`, the tangent coordinate change
`tangentCoordChange I x y` is the coordinate change between the preferred tangent trivializations
at `x` and `y`, a continuous linear equivalence
(`TangentBundle.coordChangeL_trivializationAt_eq_tangentCoordChange`).
-/

public section

open Filter Topology
open scoped Manifold

namespace TangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Tangent vectors with constant coordinates in the chart at `x₀`** converge in the tangent
bundle: `(x, B x u) → (x₀, u)` as `x → x₀`, where `B x` is the tangent coordinate change from the
chart at `x₀` to the chart at `x`. -/
theorem tendsto_mk_tangentCoordChange (x₀ : M) (u : E) :
    Tendsto (fun x ↦ (⟨x, tangentCoordChange I x₀ x x u⟩ : TangentBundle I M)) (𝓝 x₀)
      (𝓝 ⟨x₀, u⟩) := by
  set T := trivializationAt E (TangentSpace I) x₀
  refine (T.tendsto_mk_nhds_mk_iff 𝕜 (FiberBundle.mem_baseSet_trivializationAt E _ x₀)).2
    ⟨tendsto_id, tendsto_nhds_of_eventually_eq ?_⟩
  -- On the chart at `x₀`, the fibre coordinate in `T` is the tangent coordinate change back.
  filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
  exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) T
    (mem_trivializationAt_baseSet_of_mem_extChartAt_source hx) _).trans
    ((trivializationAt_snd_eq_tangentCoordChange _).trans
      ((TauCeti.tangentCoordChange_tangentCoordChange hx (mem_extChartAt_source x) u).trans
        (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x₀ u).symm))

/-- On the sources of the charts at `x` and `y`, the coordinate change between the preferred
tangent trivializations at `x` and `y`, a continuous linear equivalence, is the tangent coordinate
change from the chart at `x` to the chart at `y`. -/
theorem coordChangeL_trivializationAt_eq_tangentCoordChange {x y z : M}
    (hx : z ∈ (chartAt H x).source) (hy : z ∈ (chartAt H y).source) :
    ((trivializationAt E (TangentSpace I) x).coordChangeL 𝕜
      (trivializationAt E (TangentSpace I) y) z : E →L[𝕜] E) = tangentCoordChange I x y z :=
  (tangentBundleCore I M).trivializationAt_coordChangeL ⟨hx, hy⟩

/-- Tangent vectors with fixed coordinates in a chart form a continuous section over that
chart's source. -/
theorem continuousOn_mk_tangentCoordChange (x₀ : M) (u : E) :
    ContinuousOn (fun x ↦ (⟨x, tangentCoordChange I x₀ x x u⟩ : TangentBundle I M))
      (extChartAt I x₀).source := by
  let T := trivializationAt E (TangentSpace I) x₀
  have hbase x (hx : x ∈ (extChartAt I x₀).source) : x ∈ T.baseSet :=
    mem_trivializationAt_baseSet_of_mem_extChartAt_source hx
  refine (T.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x hx ↦ ⟨hbase x hx, Set.mem_univ u⟩)).congr ?_
  intro x hx
  let tx : TangentBundle I M := ⟨x, tangentCoordChange I x₀ x x u⟩
  have hcoord : (T tx).2 = u := by
    exact (trivializationAt_snd_eq_tangentCoordChange (x := x₀) tx.snd).trans
      (TauCeti.tangentCoordChange_tangentCoordChange hx (mem_extChartAt_source x) u)
  have heq := (T.symm_apply_apply_mk (hbase x hx) tx.snd).symm
  rw [hcoord] at heq
  exact congrArg (Bundle.TotalSpace.mk' E x) heq

end TangentBundle
