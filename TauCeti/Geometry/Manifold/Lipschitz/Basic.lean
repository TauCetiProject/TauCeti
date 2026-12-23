/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Locally Lipschitz maps between manifolds

Local Lipschitz continuity in charts needs no choice of metric on either manifold. To establish
it, one can work near each point in the preferred charts at that point and its image. For instance,
a piecewise smooth map may admit a Lipschitz estimate on a small neighbourhood meeting only
finitely many pieces.

`TauCeti.isLocallyLipschitzMap_iff_forall_mem_maximalAtlas` gives the resulting property on the
whole domain of every representative in the maximal C¹ atlases. Neighbourhoods are relative to
the range of the model, so the estimates extend to boundary points and corners.
-/

public section

open Filter Set
open scoped Manifold NNReal Topology

namespace TauCeti

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] {f : M → N}

variable (I J) in
/-- A continuous map is locally Lipschitz in charts if, near each point, its representative in
the preferred charts is Lipschitz within the range of the source model. -/
def IsLocallyLipschitzMap (f : M → N) : Prop :=
  Continuous f ∧ ∀ x, ∃ K : ℝ≥0, ∃ s ∈ 𝓝[range I] (extChartAt I x x),
    LipschitzOnWith K (writtenInExtChartAt I J x f) s

/-- The preferred-chart criterion for local Lipschitz continuity. -/
theorem isLocallyLipschitzMap_iff :
    IsLocallyLipschitzMap I J f ↔ Continuous f ∧
      ∀ x, ∃ K : ℝ≥0, ∃ s ∈ 𝓝[range I] (extChartAt I x x),
        LipschitzOnWith K (writtenInExtChartAt I J x f) s :=
  Iff.rfl

/-- A map locally Lipschitz in charts is continuous. -/
theorem IsLocallyLipschitzMap.continuous (hf : IsLocallyLipschitzMap I J f) : Continuous f :=
  hf.1

/-- On normed spaces the chart condition is ordinary local Lipschitz continuity. -/
@[simp]
theorem isLocallyLipschitzMap_modelSpace_iff {f : E → F} :
    IsLocallyLipschitzMap 𝓘(ℝ, E) 𝓘(ℝ, F) f ↔ LocallyLipschitz f := by
  simp only [isLocallyLipschitzMap_iff, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.id_comp, Function.comp_id, id_eq,
    ModelWithCorners.range_eq_univ, nhdsWithin_univ]
  exact ⟨And.right, fun h ↦ ⟨h.continuous, h⟩⟩

/-- Every C¹ map is locally Lipschitz in charts. -/
theorem _root_.ContMDiff.isLocallyLipschitzMap (hf : ContMDiff I J 1 f) :
    IsLocallyLipschitzMap I J f :=
  ⟨hf.continuous, fun x ↦ (contMDiffAt_iff.mp (hf x)).2.exists_lipschitzOnWith I.convex_range⟩

variable [IsManifold I 1 M] [IsManifold J 1 N]
  {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N G}

/-- A locally Lipschitz map is locally Lipschitz on the full overlap of any two charts
in the maximal C¹ atlases. -/
theorem IsLocallyLipschitzMap.locallyLipschitzOn_extend_comp_extend_symm
    (hf : IsLocallyLipschitzMap I J f) (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas J 1 N) :
    LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' (f ⁻¹' e'.source))
      (e'.extend J ∘ f ∘ (e.extend I).symm) := by
  intro y hy
  let x := (e.extend I).symm y
  have hx : x ∈ e.source := by
    rw [← e.extend_source (I := I)]
    exact (e.extend I).map_target hy.1
  have hfx : f x ∈ e'.source := hy.2
  have hxy : e.extend I x = y := (e.extend I).right_inv hy.1
  -- Take Lipschitz bounds for the two changes of coordinates and the preferred representative.
  obtain ⟨A, s, hs, hA⟩ := (I.contDiffWithinAt_extendCoordChange' he
    (IsManifold.chart_mem_maximalAtlas x) hx (mem_chart_source H x)).exists_lipschitzOnWith
      I.convex_range
  obtain ⟨K, t, ht, hK⟩ := hf.2 x
  obtain ⟨B, u, hu, hB⟩ := (J.contDiffWithinAt_extendCoordChange'
    (IsManifold.chart_mem_maximalAtlas (f x)) he' (mem_chart_source G (f x))
      hfx).exists_lipschitzOnWith J.convex_range
  -- Pull all three bounds back to the same neighbourhood in the new coordinates.
  let V := (chartAt H x).source ∩ (extChartAt I x ⁻¹' t) ∩
    f ⁻¹' ((chartAt G (f x)).source ∩ (extChartAt J (f x) ⁻¹' u))
  have hV : V ∈ 𝓝 x :=
    inter_mem (inter_mem (chart_source_mem_nhds H x)
      (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) ht))
      (hf.continuous.continuousAt.preimage_mem_nhds (inter_mem (chart_source_mem_nhds G (f x))
        (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source (f x)) hu)))
  have hW := inter_mem hs (mem_nhdsWithin_of_mem_nhds (e.extend_preimage_mem_nhds hx hV))
  rw [hxy] at hW
  refine ⟨B * (K * A), _, nhdsWithin_mono y
    (inter_subset_left.trans e.extend_target_subset_range) hW, ?_⟩
  -- Cancel the intermediate charts one at a time on the common neighbourhood.
  rw [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans] at hA hB
  have h₁ : LipschitzOnWith (K * A) (extChartAt J (f x) ∘ f ∘ (e.extend I).symm)
      (s ∩ (e.extend I).symm ⁻¹' V) := by
    have hA' := hA.mono (inter_subset_left (t := (e.extend I).symm ⁻¹' V))
    refine (hK.comp hA' (fun _ hz ↦ hz.2.1.2)).congr fun z hz ↦ ?_
    simp only [Function.comp_apply, writtenInExtChartAt, extChartAt,
      OpenPartialHomeomorph.extend_left_inv _ hz.2.1.1]
  refine (hB.comp h₁ (fun _ hz ↦ hz.2.2.2)).congr fun z hz ↦ ?_
  simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_left_inv _ hz.2.2.1]

/-- Local Lipschitz continuity is equivalent to continuity and local Lipschitz continuity of
every representative in the maximal C¹ atlases. -/
theorem isLocallyLipschitzMap_iff_forall_mem_maximalAtlas :
    IsLocallyLipschitzMap I J f ↔ Continuous f ∧
      ∀ e ∈ IsManifold.maximalAtlas I 1 M, ∀ e' ∈ IsManifold.maximalAtlas J 1 N,
        LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' (f ⁻¹' e'.source))
          (e'.extend J ∘ f ∘ (e.extend I).symm) := by
  refine ⟨fun hf ↦ ⟨hf.continuous, fun _ he _ he' ↦
    hf.locallyLipschitzOn_extend_comp_extend_symm he he'⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun x ↦ ?_⟩⟩
  have hs := inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x)
    (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (I := I)
      (hc.continuousAt.preimage_mem_nhds (chart_source_mem_nhds G (f x)))))
  obtain ⟨K, s, hs', hK⟩ := h _ (IsManifold.chart_mem_maximalAtlas x) _
    (IsManifold.chart_mem_maximalAtlas (f x)) (mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range x (mem_extChartAt_target x)) hs)
  exact ⟨K, s, nhdsWithin_le_of_mem hs hs', hK⟩

end TauCeti
