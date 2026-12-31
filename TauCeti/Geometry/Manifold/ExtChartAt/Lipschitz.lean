/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Transporting Lipschitz bounds through extended charts

A map that is Lipschitz in one extended chart remains locally Lipschitz after composition
with a function that is `C¹` in those coordinates. In particular this applies to a change
of charts, even at corners, since the model has convex range.

This file also defines `ModelWithCorners.LocallyBiLipschitzExtChart`, expressing that every
extended chart is locally bi-Lipschitz with respect to the manifold extended pseudometric `edist`,
together with its characterization `ModelWithCorners.locallyBiLipschitzExtChart_iff` and
elimination lemmas `ModelWithCorners.LocallyBiLipschitzExtChart.exists_open` and
`ModelWithCorners.LocallyBiLipschitzExtChart.exists_open_dist`.
-/

public section

open Filter Set
open scoped NNReal Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  {e : OpenPartialHomeomorph M H} {X : Type*} [PseudoEMetricSpace X]
  {γ : X → M} {s U : Set X} {t : X} {K : ℝ≥0}

/-- A map that is Lipschitz near `t` within `s` in an extended chart is continuous there. -/
theorem LipschitzOnWith.continuousWithinAt_of_extend
    (hK : LipschitzOnWith K (e.extend I ∘ γ) U) (ht : t ∈ s) (hU : U ∈ 𝓝[s] t)
    (hmaps : MapsTo γ U (e.extend I).source) : ContinuousWithinAt γ s t := by
  rw [e.extend_source] at hmaps
  have htU := mem_of_mem_nhdsWithin ht hU
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hU
  exact (e.tendsto_extend_comp_iff (I := I) (g := γ)
    (eventually_mem_nhdsWithin.mono fun _ hr ↦ hmaps hr) (hmaps htU)).mp (hK.continuousOn t htU)

/-- If `γ` is Lipschitz near `t` in an extended chart and `f` is `C¹` in that chart at `γ t`,
then `f ∘ γ` is Lipschitz on a neighborhood of `t` relative to `s`. -/
theorem LipschitzOnWith.exists_lipschitzOnWith_comp_of_extend
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hK : LipschitzOnWith K (e.extend I ∘ γ) U) (ht : t ∈ s) (hU : U ∈ 𝓝[s] t)
    (hmaps : MapsTo γ U (e.extend I).source)
    (hf : ContDiffWithinAt ℝ 1 (f ∘ (e.extend I).symm) (range I) (e.extend I (γ t))) :
    ∃ L, ∃ V ∈ 𝓝[s] t, LipschitzOnWith L (f ∘ γ) V := by
  obtain ⟨L, W, hW, hL⟩ := hf.exists_lipschitzOnWith I.convex_range
  have hcont : ContinuousWithinAt (e.extend I ∘ γ) s t :=
    (hK.continuousOn t (mem_of_mem_nhdsWithin ht hU)).mono_of_mem_nhdsWithin hU
  have hrange : Tendsto (e.extend I ∘ γ) (𝓝[s] t) (𝓝[range I] (e.extend I (γ t))) :=
    tendsto_nhdsWithin_iff.2 ⟨hcont, .of_forall fun r ↦ by
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, mem_range_self]⟩
  refine ⟨L * K, U ∩ (e.extend I ∘ γ) ⁻¹' W, inter_mem hU (hrange hW),
    (hL.comp (hK.mono inter_subset_left) fun _ hr ↦ hr.2).congr fun r hr ↦ ?_⟩
  simp only [Function.comp_apply, (e.extend I).left_inv (hmaps hr.1)]

open IsManifold in
/-- A Lipschitz bound in one extended chart gives a local bound in any other chart of the
maximal `C¹` atlas whose source contains `γ t`. -/
theorem LipschitzOnWith.exists_lipschitzOnWith_extend_of_mem_source [ChartedSpace H M]
    {f : OpenPartialHomeomorph M H} (hK : LipschitzOnWith K (e.extend I ∘ γ) U)
    (ht : t ∈ s) (hU : U ∈ 𝓝[s] t) (hmaps : MapsTo γ U (e.extend I).source)
    (he : e ∈ maximalAtlas I 1 M) (hf : f ∈ maximalAtlas I 1 M) (hy : γ t ∈ (f.extend I).source) :
    ∃ V ∈ 𝓝[s] t, ∃ L : ℝ≥0,
      MapsTo γ V (f.extend I).source ∧ LipschitzOnWith L (f.extend I ∘ γ) V := by
  have hx := hmaps (mem_of_mem_nhdsWithin ht hU)
  -- The extended coordinate change is the inverse of `e.extend I` followed by `f.extend I`.
  have hd : ContDiffWithinAt ℝ 1 (f.extend I ∘ (e.extend I).symm) (range I) (e.extend I (γ t)) :=
    I.contDiffWithinAt_extendCoordChange' he hf (by rwa [e.extend_source] at hx)
      (by rwa [f.extend_source] at hy)
  obtain ⟨L, V, hV, hL⟩ := hK.exists_lipschitzOnWith_comp_of_extend ht hU hmaps hd
  have hsource : γ ⁻¹' (f.extend I).source ∈ 𝓝[s] t :=
    hK.continuousWithinAt_of_extend ht hU hmaps (f.isOpen_extend_source.mem_nhds hy)
  exact ⟨V ∩ γ ⁻¹' (f.extend I).source, inter_mem hV hsource, L, fun _ hr ↦ hr.2,
    hL.mono inter_subset_left⟩

section LocallyBiLipschitz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [PseudoEMetricSpace M] [ChartedSpace H M]

/-- Local bi-Lipschitz equivalence between extended charts and the manifold extended pseudometric
`edist`. This property depends only on the manifold extended pseudometric and not on any
tangent-bundle norm. -/
def ModelWithCorners.LocallyBiLipschitzExtChart : Prop :=
  ∀ p q : M, q ∈ (extChartAt I p).source →
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ∀ z ∈ W,
        ENNReal.ofReal (C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖) ≤ edist y z ∧
        edist y z ≤ ENNReal.ofReal (C * ‖extChartAt I p y - extChartAt I p z‖)

/-- Characterization of `ModelWithCorners.LocallyBiLipschitzExtChart`. -/
theorem ModelWithCorners.locallyBiLipschitzExtChart_iff :
    I.LocallyBiLipschitzExtChart M ↔
      ∀ p q : M, q ∈ (extChartAt I p).source →
        ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
          ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ∀ z ∈ W,
            ENNReal.ofReal (C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖) ≤ edist y z ∧
            edist y z ≤ ENNReal.ofReal (C * ‖extChartAt I p y - extChartAt I p z‖) :=
  Iff.rfl

/-- Extract a local bi-Lipschitz neighborhood around `q ∈ (extChartAt I p).source` from
`ModelWithCorners.LocallyBiLipschitzExtChart`. -/
theorem ModelWithCorners.LocallyBiLipschitzExtChart.exists_open {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
    (h : I.LocallyBiLipschitzExtChart M) {p q : M} (hq : q ∈ (extChartAt I p).source) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ∀ z ∈ W,
        ENNReal.ofReal (C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖) ≤ edist y z ∧
        edist y z ≤ ENNReal.ofReal (C * ‖extChartAt I p y - extChartAt I p z‖) :=
  h p q hq

/-- Extract a local real-distance bi-Lipschitz neighborhood around `q ∈ (extChartAt I p).source`
from `ModelWithCorners.LocallyBiLipschitzExtChart` on a pseudometric space. -/
theorem ModelWithCorners.LocallyBiLipschitzExtChart.exists_open_dist {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
    (h : I.LocallyBiLipschitzExtChart M) {p q : M} (hq : q ∈ (extChartAt I p).source) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ W ⊆ (extChartAt I p).source ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ∀ z ∈ W,
        C⁻¹ * ‖extChartAt I p y - extChartAt I p z‖ ≤ dist y z ∧
        dist y z ≤ C * ‖extChartAt I p y - extChartAt I p z‖ := by
  obtain ⟨W, hWo, hqW, hWs, C, hCpos, hbi⟩ := h.exists_open hq
  refine ⟨W, hWo, hqW, hWs, C, hCpos, fun y hy z hz ↦ ?_⟩
  obtain ⟨hlo, hup⟩ := hbi y hy z hz
  rw [edist_dist] at hlo hup
  exact ⟨(ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hlo,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hup⟩

end LocallyBiLipschitz
