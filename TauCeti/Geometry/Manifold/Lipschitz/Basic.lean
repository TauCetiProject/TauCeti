/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Geometry.Manifold.ContMDiff.Holder.ChartRange
import TauCeti.Geometry.Manifold.ContMDiff.Holder.MaximalAtlas

/-!
# Locally Lipschitz maps between manifolds

Local Lipschitz continuity in charts is the order-zero, exponent-one case of
`TauCeti.ContMDiffHolder`. It needs no metric on either manifold. By
`TauCeti.contMDiffHolder_zero_one_iff`, one can work near each point in the preferred charts
at that point and its image, and `TauCeti.contMDiffHolderAt_zero_one_iff` is the same criterion at a
single point. For instance, a piecewise smooth map may admit a Lipschitz estimate
on a small neighbourhood meeting only finitely many pieces.

`TauCeti.contMDiffHolder_zero_one_iff_forall_mem_maximalAtlas` gives the resulting property on the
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

/-- The preferred-chart criterion for local Lipschitz continuity at a point: `f` is continuous at
`x`, and its representative in the preferred charts is Lipschitz on a neighbourhood of the chart
point of `x` within the range of the model. -/
theorem contMDiffHolderAt_zero_one_iff {x : M} :
    ContMDiffHolderAt I J 0 1 f x ↔ ContinuousAt f x ∧
      ∃ K : ℝ≥0, ∃ s ∈ 𝓝[range I] (extChartAt I x x),
        LipschitzOnWith K (writtenInExtChartAt I J x f) s := by
  constructor
  · intro hx
    obtain ⟨s, hs, K, hK⟩ := (contMDiffHolderAt_iff_exists_mem_nhds hx.contMDiffAt).mp hx
    rw [holderOnWith_iteratedFDerivWithin_zero_iff, holderOnWith_one] at hK
    exact ⟨hx.continuousAt, K, s ∩ range I,
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨s, hs, le_rfl⟩, hK⟩
  · rintro ⟨hc, K, t, ht, hK⟩
    obtain ⟨s, hs, hst⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
    -- The Lipschitz bound makes the representative continuous near the chart point, which is the
    -- order-zero regularity that the Hölder condition is tested against.
    have hz : extChartAt I x x ∈ range I :=
      extChartAt_target_subset_range x (mem_extChartAt_target x)
    have hd : ContMDiffAt I J 0 f x := contMDiffAt_iff.mpr ⟨hc, (contDiffWithinAt_zero hz).mpr
      ⟨t, ht, hK.continuousOn.mono inter_subset_right⟩⟩
    refine (contMDiffHolderAt_iff_exists_mem_nhds (k := 0) hd).mpr ⟨s, hs, K, ?_⟩
    rw [holderOnWith_iteratedFDerivWithin_zero_iff, holderOnWith_one]
    exact hK.mono hst

/-- The preferred-chart criterion for local Lipschitz continuity. -/
theorem contMDiffHolder_zero_one_iff :
    ContMDiffHolder I J 0 1 f ↔ Continuous f ∧
      ∀ x, ∃ K : ℝ≥0, ∃ s ∈ 𝓝[range I] (extChartAt I x x),
        LipschitzOnWith K (writtenInExtChartAt I J x f) s := by
  simp only [contMDiffHolder_iff, contMDiffHolderAt_zero_one_iff, forall_and,
    continuous_iff_continuousAt]

/-- On normed spaces the chart condition is ordinary local Lipschitz continuity. -/
@[simp]
theorem contMDiffHolder_zero_one_modelSpace_iff {f : E → F} :
    ContMDiffHolder 𝓘(ℝ, E) 𝓘(ℝ, F) 0 1 f ↔ LocallyLipschitz f := by
  simp only [contMDiffHolder_zero_one_iff, writtenInExtChartAt_model_space,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    ModelWithCorners.range_eq_univ, nhdsWithin_univ]
  exact ⟨And.right, fun h ↦ ⟨h.continuous, h⟩⟩

variable {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N G}

/-- A locally Lipschitz map is locally Lipschitz on the full overlap of any two charts
in the maximal C¹ atlases. -/
theorem ContMDiffHolder.locallyLipschitzOn_extend_comp_extend_symm
    (hf : ContMDiffHolder I J 0 1 f) (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas J 1 N) :
    LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' (f ⁻¹' e'.source))
      (e'.extend J ∘ f ∘ (e.extend I).symm) := by
  intro y hy
  let x := (e.extend I).symm y
  have hx : x ∈ e.source := by
    rw [← e.extend_source (I := I)]
    exact (e.extend I).map_target hy.1
  have hfx : f x ∈ e'.source := hy.2
  have hxy : extChartAt I (e x) (e x) = y := by
    rw [extChartAt_self_apply]
    exact (e.extend I).right_inv hy.1
  have h := (contMDiffHolderAt_iff_of_mem_maximalAtlas (k := 0) le_rfl he he' hx hfx).mp
    (contMDiffHolder_iff.mp hf x)
  obtain ⟨-, r, hr, K, -, -, hK⟩ := contMDiffHolderAt_iff.mp h.2
  rw [holderOnWith_iteratedFDerivWithin_zero_iff, holderOnWith_one] at hK
  have hrep : writtenInExtChartAt I J (e x) (e' ∘ f ∘ e.symm) =
      e'.extend J ∘ f ∘ (e.extend I).symm := by
    simp only [mfld_simps, Function.comp_assoc]
  rw [hrep, hxy] at hK
  refine ⟨K, _, nhdsWithin_mono y (inter_subset_left.trans e.extend_target_subset_range) ?_, hK⟩
  exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hr)

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- Local Lipschitz continuity is equivalent to continuity and local Lipschitz continuity of
every representative in the maximal C¹ atlases. -/
theorem contMDiffHolder_zero_one_iff_forall_mem_maximalAtlas :
    ContMDiffHolder I J 0 1 f ↔ Continuous f ∧
      ∀ e ∈ IsManifold.maximalAtlas I 1 M, ∀ e' ∈ IsManifold.maximalAtlas J 1 N,
        LocallyLipschitzOn ((e.extend I).target ∩ (e.extend I).symm ⁻¹' (f ⁻¹' e'.source))
          (e'.extend J ∘ f ∘ (e.extend I).symm) := by
  refine ⟨fun hf ↦ ⟨hf.contMDiff.continuous, fun _ he _ he' ↦
    hf.locallyLipschitzOn_extend_comp_extend_symm he he'⟩, fun ⟨hc, h⟩ ↦
    contMDiffHolder_zero_one_iff.mpr ⟨hc, fun x ↦ ?_⟩⟩
  have hs := inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x)
    (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (I := I)
      (hc.continuousAt.preimage_mem_nhds (chart_source_mem_nhds G (f x)))))
  -- For the preferred charts, `(chartAt H x).extend I` is `extChartAt I x` by definition,
  -- so the representative in `h` is `writtenInExtChartAt I J x f`.
  obtain ⟨K, s, hs', hK⟩ := h _ (IsManifold.chart_mem_maximalAtlas x) _
    (IsManifold.chart_mem_maximalAtlas (f x)) (mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range x (mem_extChartAt_target x)) hs)
  exact ⟨K, s, nhdsWithin_le_of_mem hs hs', hK⟩

end TauCeti
