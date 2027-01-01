/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Images of open sets in extended charts

For a boundaryless model, the extended chart at a point maps open subsets of its source to open
subsets of the model vector space (`IsOpen.image_extChartAt`): the image is the preimage of the
set under the continuous inverse chart, inside the open chart target. This is the open-set
counterpart of `MeasurableSet.image_extChartAt`. Likewise the part of the chart target that the
inverse chart maps into an open set is open (`isOpen_extChartAt_target_inter_preimage`), so
iterated derivatives within it agree with those within the whole chart target
(`iteratedFDerivWithin_extChartAt_target_inter_preimage`). For a map `u : M → N`, the part of the
chart target at `x₀` that `u` sends into the chart source at `y₀`
(`TauCeti.chartPreimageDomain`) is therefore open when `u` is continuous
(`TauCeti.isOpen_chartPreimageDomain`). For any model, the part of the chart target that the
inverse chart maps into an open set is locally closed
(`TauCeti.isLocallyClosed_extChartAt_target_inter_preimage`). For any model, in a Hausdorff manifold
the image under the inverse chart of a compact subset of the chart target is closed
(`IsCompact.isClosed_extChartAt_symm_image`), and so is the set of points of the chart source with
coordinates in it (`IsCompact.isClosed_extChartAt_source_inter_preimage`). For any model, the
points of a compact subset of the chart target which the inverse chart maps into an open set have
closed balls of a common radius, intersected with the range of the model, with the same property
(`IsCompact.exists_pos_forall_closedBall_inter_range_subset`). A continuous map on
`M` is uniformly continuous in the chart coordinates of the points whose coordinates lie in a
closed ball inside the chart target
(`Continuous.exists_pos_forall_norm_extChartAt_sub_lt_dist_lt`). For a boundaryless model, the balls
of a small radius around the coordinates of the points of a compact set lie in the chart target and
are mapped into a given open neighbourhood of the set
(`IsCompact.eventually_ball_extChartAt_subset`). Over `ℝ`, a `C¹` map written in two charts has
values and derivatives on these balls which are uniformly close to those at the centres
(`IsCompact.eventually_norm_fderiv_writtenInCharts_sub_lt`).

For a map `Φ` of a set `s` into `M`, for any model, the image `Φ '' s` read in an extended chart is
the image of the part of `s` over the chart source under `Φ` read in the chart
(`image_extChartAt_comp`, `image_extChartAt_comp_eventuallyEqSet`), and a left inverse of `Φ` on `s`
gives one of `Φ` read in the chart (`Set.LeftInvOn.comp_extChartAt_symm`).

Any extended chart, for any model, maps a compact subset of its source to a compact subset of its
target (`OpenPartialHomeomorph.isCompact_extend_image`,
`OpenPartialHomeomorph.extend_image_subset_target`).
-/

public section

open Set
open scoped Manifold Topology

section WrittenInCharts

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- **Uniform estimates for a `C¹` map written in charts.** Let the model of `M` be boundaryless,
let `h : M → N` be `C¹` on the open set `O`, and let `Q` be a compact subset of `O` and of the
source of the extended chart at `p`, which `h` maps into the source of the extended chart at `q`.
For `ε > 0` and all small `ρ > 0`, for every `x ∈ Q`, the expression of `h` in these charts is
defined and `C¹` at the points of the ball of radius `ρ` around the image of `x`, and its values and
derivatives there differ by less than `ε` from those at the image of `x`. -/
theorem IsCompact.eventually_norm_fderiv_writtenInCharts_sub_lt [I.Boundaryless] {Q O : Set M}
    (hQ : IsCompact Q) (hO : IsOpen O) (hQO : Q ⊆ O) {h : M → N} (hh : ContMDiffOn I J 1 h O)
    {p : M} {q : N} (hp : Q ⊆ (extChartAt I p).source) (hq : MapsTo h Q (extChartAt J q).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ Q, ∀ a ∈ Metric.ball (extChartAt I p x) ρ,
      a ∈ (extChartAt I p).target ∧ h ((extChartAt I p).symm a) ∈ (extChartAt J q).source ∧
        ContDiffAt ℝ 1 (extChartAt J q ∘ h ∘ (extChartAt I p).symm) a ∧
        ‖extChartAt J q (h ((extChartAt I p).symm a)) - extChartAt J q (h x)‖ < ε ∧
        ‖fderiv ℝ (extChartAt J q ∘ h ∘ (extChartAt I p).symm) a -
          fderiv ℝ (extChartAt J q ∘ h ∘ (extChartAt I p).symm) (extChartAt I p x)‖ < ε := by
  set W : Set E := (extChartAt I p).target ∩
    (extChartAt I p).symm ⁻¹' (O ∩ h ⁻¹' (extChartAt J q).source)
  have hW : IsOpen W := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p)
    (hh.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source q))
  have hG : ContDiffOn ℝ 1 (extChartAt J q ∘ h ∘ (extChartAt I p).symm) W := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := q)).comp
      (hh.comp ((contMDiffOn_extChartAt_symm p).mono inter_subset_left) fun a ha ↦ ha.2.1)
      fun a ha ↦ ?_)
    rw [mem_preimage, ← extChartAt_source J]
    exact ha.2.2
  filter_upwards [hG.eventually_forall_norm_fderiv_sub_lt
    (hQ.image_of_continuousOn ((continuousOn_extChartAt p).mono hp)) hW (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(extChartAt I p).map_source (hp hx), ?_⟩
      rw [mem_preimage, (extChartAt I p).left_inv (hp hx)]
      exact ⟨hQO hx, hq hx⟩) hε] with ρ hρ x hx a ha
  obtain ⟨haW, h₁, h₂⟩ := hρ _ (mem_image_of_mem _ hx) a ha
  refine ⟨haW.1, haW.2.2, hG.contDiffAt (hW.mem_nhds haW), ?_, h₂⟩
  simpa only [Function.comp_apply, (extChartAt I p).left_inv (hp hx)] using h₁

end WrittenInCharts

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M]

omit [I.Boundaryless] [ChartedSpace H M] in
/-- An extended chart maps a subset of its source into its target. -/
theorem OpenPartialHomeomorph.extend_image_subset_target (e : OpenPartialHomeomorph M H)
    {s : Set M} (hs : s ⊆ e.source) : e.extend I '' s ⊆ (e.extend I).target :=
  ((e.extend I).mapsTo.mono_left (e.extend_source (I := I) ▸ hs)).image_subset

omit [I.Boundaryless] [ChartedSpace H M] in
/-- The image in an extended chart of a compact subset of its source is compact. -/
theorem OpenPartialHomeomorph.isCompact_extend_image (e : OpenPartialHomeomorph M H) {s : Set M}
    (hs : IsCompact s) (hse : s ⊆ e.source) : IsCompact (e.extend I '' s) :=
  hs.image_of_continuousOn (e.continuousOn_extend.mono (e.extend_source (I := I) ▸ hse))

/-- For a boundaryless model, the image in the extended chart at `x` of an open subset of its
source is open. -/
theorem IsOpen.image_extChartAt {s : Set M} (hs : IsOpen s) (x : M)
    (hsub : s ⊆ (extChartAt I x).source) : IsOpen (extChartAt I x '' s) := by
  rw [← inter_eq_right.2 hsub, (extChartAt I x).image_source_inter_eq']
  exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hs

/-- For a boundaryless model, the part of the extended chart target at `x` that the inverse chart
maps into an open set `U` is open. -/
theorem isOpen_extChartAt_target_inter_preimage {U : Set M} (hU : IsOpen U) (x : M) :
    IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
  (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU

omit [I.Boundaryless] in
/-- For any model, the part of the extended chart target at `x` that the inverse chart maps into an
open set `U` is locally closed. -/
theorem TauCeti.isLocallyClosed_extChartAt_target_inter_preimage {U : Set M} (hU : IsOpen U)
    (x : M) : IsLocallyClosed ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x) U hU
  rw [inter_comm, hOeq]
  exact hO.isLocallyClosed.inter (isLocallyClosed_extChartAt_target x)

/-- For a boundaryless model, at points of the extended chart target that the inverse chart maps
into an open set `U`, iterated derivatives within the chart target agree with those within the
part of it mapped into `U`, since both sets are open. -/
theorem iteratedFDerivWithin_extChartAt_target_inter_preimage {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {U : Set M} (hU : IsOpen U) {x : M} {n : ℕ} {g : E → F} {y : E}
    (hy : y ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    iteratedFDerivWithin 𝕜 n g (extChartAt I x).target y =
      iteratedFDerivWithin 𝕜 n g ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) y := by
  rw [iteratedFDerivWithin_of_isOpen n (isOpen_extChartAt_target x) hy.1,
    iteratedFDerivWithin_of_isOpen n (isOpen_extChartAt_target_inter_preimage hU x) hy]

omit [I.Boundaryless] in
/-- In a Hausdorff manifold, the image under the inverse extended chart at `x` of a compact subset
`K` of the chart target is closed. -/
theorem IsCompact.isClosed_extChartAt_symm_image [T2Space M] {K : Set E} (hK : IsCompact K)
    (x : M) (hKt : K ⊆ (extChartAt I x).target) : IsClosed ((extChartAt I x).symm '' K) :=
  (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt)).isClosed

omit [I.Boundaryless] in
/-- In a Hausdorff manifold, the points of the source of the extended chart at `x` whose chart
coordinates lie in a compact subset `K` of the chart target form a closed set: it is the image of
`K` under the inverse chart. -/
theorem IsCompact.isClosed_extChartAt_source_inter_preimage [T2Space M] {K : Set E}
    (hK : IsCompact K) (x : M) (hKt : K ⊆ (extChartAt I x).target) :
    IsClosed ((extChartAt I x).source ∩ extChartAt I x ⁻¹' K) := by
  rw [← (extChartAt I x).symm_image_eq_source_inter_preimage hKt]
  exact hK.isClosed_extChartAt_symm_image x hKt

omit [I.Boundaryless] in
/-- **Uniform balls in a chart, relative to the range of the model.** Let `U` be open in `M` and
`K` a compact subset of the target of the extended chart at `x` which the inverse chart maps into
`U`. There is `R > 0` such that, for every `z ∈ K`, the part of `closedBall z R` in the range of
the model lies in the chart target and is mapped into `U` by the inverse chart. -/
theorem IsCompact.exists_pos_forall_closedBall_inter_range_subset {K : Set E} (hK : IsCompact K)
    {U : Set M} (hU : IsOpen U) (x : M)
    (hKU : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :
    ∃ R > 0, ∀ z ∈ K, Metric.closedBall z R ∩ range I ⊆
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U := by
  -- The set is the trace on `range I` of an open set `W`, which contains a thickening of `K`.
  set W := I.symm ⁻¹' ((chartAt H x).target ∩ (chartAt H x).symm ⁻¹' U)
  have hW : IsOpen W := ((chartAt H x).isOpen_inter_preimage_symm hU).preimage I.continuous_symm
  have hWt : W ∩ range I = (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U := by
    ext y
    simp only [W, extChartAt_target, extChartAt_coe_symm, mem_inter_iff, mem_preimage,
      Function.comp_apply]
    tauto
  obtain ⟨R, hR, hRW⟩ := hK.exists_cthickening_subset_open hW fun z hz => (hWt ▸ hKU hz).1
  exact ⟨R, hR, fun z hz => hWt ▸ inter_subset_inter_left _
    ((Metric.closedBall_subset_cthickening hz R).trans hRW)⟩

/-- **Uniform balls in a chart.** For a boundaryless model, let `O` be open in `M` and let `N` be a
compact subset of `O` and of the source of the extended chart at `p`. The balls of every small
radius around the coordinates of the points of `N` lie in the chart target and are mapped into `O`
by the inverse chart. -/
theorem IsCompact.eventually_ball_extChartAt_subset {N O : Set M} (hN : IsCompact N)
    (hO : IsOpen O) (hNO : N ⊆ O) {p : M} (hNs : N ⊆ (extChartAt I p).source) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ N,
      Metric.ball (extChartAt I p x) ρ ⊆ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O := by
  obtain ⟨R, hR, h⟩ := (hN.image_of_continuousOn
    ((continuousOn_extChartAt p).mono hNs)).exists_pos_forall_closedBall_inter_range_subset
      (I := I) hO p (by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨(extChartAt I p).map_source (hNs hx), ?_⟩
        rw [mem_preimage, (extChartAt I p).left_inv (hNs hx)]
        exact hNO hx)
  filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ x hx a ha
  refine h _ (mem_image_of_mem _ hx) ⟨Metric.ball_subset_closedBall
    (Metric.ball_subset_ball hρ.2.le ha), ?_⟩
  rw [I.range_eq_univ]
  exact mem_univ a

omit [I.Boundaryless] in
/-- **Uniform continuity in a chart on a closed ball.** Let `g : M → Y` be continuous into a
pseudometric space and let the closed ball of radius `r` about the chart coordinates `y₀` of `x`
lie in the target of the extended chart at `x`. For every `ε > 0` there is `δ > 0` such that any
two points of the chart source with coordinates in this ball, whose coordinates are less than `δ`
apart, have images under `g` less than `ε` apart. -/
theorem Continuous.exists_pos_forall_norm_extChartAt_sub_lt_dist_lt [ProperSpace E] {Y : Type*}
    [PseudoMetricSpace Y]
    {g : M → Y} (hg : Continuous g) (x : M) {y₀ : E} {r : ℝ}
    (hr : Metric.closedBall y₀ r ⊆ (extChartAt I x).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x₁ ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.closedBall y₀ r,
      ∀ x₂ ∈ (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.closedBall y₀ r,
        ‖extChartAt I x x₁ - extChartAt I x x₂‖ < δ → dist (g x₁) (g x₂) < ε := by
  have huc : UniformContinuousOn (g ∘ (extChartAt I x).symm) (Metric.closedBall y₀ r) :=
    (isCompact_closedBall y₀ r).uniformContinuousOn_of_continuous
      (hg.comp_continuousOn ((continuousOn_extChartAt_symm x).mono hr))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨δ, hδ, fun x₁ hx₁ x₂ hx₂ h₁₂ ↦ ?_⟩
  have h' := h _ hx₁.2 _ hx₂.2 (by rwa [dist_eq_norm])
  rwa [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hx₁.1,
    (extChartAt I x).left_inv hx₂.1] at h'

section Comp

variable {α : Type*} {Φ : α → M} {g : M → α} {s : Set α}

omit [I.Boundaryless] in
/-- The image of a set under a map into a manifold, read in an extended chart. -/
theorem image_extChartAt_comp (x : M) :
    (extChartAt I x ∘ Φ) '' (s ∩ Φ ⁻¹' (extChartAt I x).source) =
      (extChartAt I x).symm ⁻¹' (Φ '' s) ∩ (extChartAt I x).target := by
  rw [image_comp, image_inter_preimage, inter_comm, (extChartAt I x).image_source_inter_eq',
    inter_comm]

omit [I.Boundaryless] in
/-- Near the image of the base point, the image of `image_extChartAt_comp` is the set within which
derivatives on the manifold are taken. -/
theorem image_extChartAt_comp_eventuallyEqSet (x : M) :
    (extChartAt I x ∘ Φ) '' (s ∩ Φ ⁻¹' (extChartAt I x).source) =ᶠ[𝓝 (extChartAt I x x)]
      ((extChartAt I x).symm ⁻¹' (Φ '' s) ∩ range I : Set E) := by
  rw [image_extChartAt_comp, ← nhdsWithin_eq_iff_eventuallyEqSet, nhdsWithin_inter,
    nhdsWithin_inter, nhdsWithin_extChartAt_target_eq]

omit [I.Boundaryless] in
/-- A left inverse of `Φ`, read in an extended chart. -/
theorem Set.LeftInvOn.comp_extChartAt_symm (hg : LeftInvOn g Φ s) (x : M) :
    LeftInvOn (g ∘ (extChartAt I x).symm) (extChartAt I x ∘ Φ)
      (s ∩ Φ ⁻¹' (extChartAt I x).source) := fun v hv ↦ by
  simp only [Function.comp_apply, (extChartAt I x).left_inv hv.2, hg hv.1]

end Comp

namespace TauCeti

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] {u : M → N}

omit [I.Boundaryless] in
variable (I J) in
/-- The points of the target of the extended chart at `x₀` that `u` maps, through the inverse
chart, into the source of the extended chart at `y₀`. The coefficients of a family of linear maps
along `u` in the preferred charts at `x₀` and `y₀` are read on this set. -/
noncomputable def chartPreimageDomain (x₀ : M) (y₀ : N) (u : M → N) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' (extChartAt J y₀).source)

omit [I.Boundaryless] in
/-- Membership in `TauCeti.chartPreimageDomain`. -/
@[simp] theorem mem_chartPreimageDomain {x₀ : M} {y₀ : N} {y : E} :
    y ∈ chartPreimageDomain I J x₀ y₀ u ↔
      y ∈ (extChartAt I x₀).target ∧ u ((extChartAt I x₀).symm y) ∈ (extChartAt J y₀).source :=
  Iff.rfl

omit [I.Boundaryless] in
/-- A map into a normed space sends the whole target of a source chart into the chart of the normed
space. -/
@[simp] theorem chartPreimageDomain_modelWithCornersSelf {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (u : M → F) (x₀ : M) (y₀ : F) :
    chartPreimageDomain I 𝓘(𝕜, F) x₀ y₀ u = (extChartAt I x₀).target :=
  ext fun y ↦ by simp

omit [I.Boundaryless] in
/-- The inverse chart at `x₀`, and `u` after it, send a point of `TauCeti.chartPreimageDomain`
into the sources of the preferred charts at `x₀` and `y₀`. -/
theorem symm_mem_chartAt_source_of_mem_chartPreimageDomain {x₀ : M} {y₀ : N} {y : E}
    (hy : y ∈ chartPreimageDomain I J x₀ y₀ u) :
    (extChartAt I x₀).symm y ∈ (chartAt H x₀).source ∧
      u ((extChartAt I x₀).symm y) ∈ (chartAt H' y₀).source :=
  ⟨extChartAt_symm_mem_chart_source hy.1, by
    simpa only [extChartAt_source] using (mem_chartPreimageDomain.1 hy).2⟩

/-- For a boundaryless source model and a continuous map `u`, the part of the chart target at `x₀`
that `u` maps into the chart source at `y₀` is open. -/
theorem isOpen_chartPreimageDomain (hu : Continuous u) (x₀ : M) (y₀ : N) :
    IsOpen (chartPreimageDomain I J x₀ y₀ u) :=
  isOpen_extChartAt_target_inter_preimage (hu.isOpen_preimage _ (isOpen_extChartAt_source y₀)) x₀

end TauCeti
