/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.PiecewisePath
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.Measure
import TauCeti.Geometry.Manifold.ExtChartAt.Lipschitz
import TauCeti.Order.Interval.Set.Piecewise
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz.Union

/-!
# Locally Lipschitz curves in a manifold

A curve `γ : ℝ → M` in a manifold is *locally Lipschitz* on a set `s` of parameters,
`IsLocallyLipschitzCurveOn I γ s`, when near every parameter `t ∈ s` it stays in the extended chart
at `γ t` and is Lipschitz there when read in that chart. No distance on `M` is involved. The
definition does not depend on the charts, because the coordinate changes of a `C¹` manifold are
locally Lipschitz, at boundary and corner points too.

Locally Lipschitz curves are closed under restriction, concatenation, locally Lipschitz changes of
parameter and composition with `C¹` maps, and piecewise `C¹` curves are locally Lipschitz. In a
finite-dimensional manifold they are differentiable at almost every parameter, by Rademacher's
theorem.

## Main definitions

* `TauCeti.Manifold.IsLocallyLipschitzCurveOn I γ s`: `γ` is locally Lipschitz on `s`.

## Main results

* `TauCeti.Manifold.isLocallyLipschitzCurveOn_iff_extChartAt` and
  `TauCeti.Manifold.isLocallyLipschitzCurveOn_iff_exists_mem_maximalAtlas`: chart independence,
  including charts from the maximal `C¹` atlas.
* `TauCeti.Manifold.IsLocallyLipschitzCurveOn.trans`,
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.if_le`,
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.comp` and
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.map`: concatenation, changes of parameter and images.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.isLocallyLipschitzCurveOn`: piecewise `C¹` curves are
  locally Lipschitz.
* `TauCeti.Manifold.IsLocallyLipschitzCurveOn.ae_mdifferentiableWithinAt` and
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.ae_mdifferentiableAt`: Rademacher's theorem.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ δ : ℝ → M} {φ : ℝ → ℝ} {s u : Set ℝ} {a b c t : ℝ}

/-- A curve `γ` is *locally Lipschitz* on a set `s` of parameters when, near every `t ∈ s`, it stays
in the source of the extended chart at `γ t` and is Lipschitz there when read in that chart. The
chart may be replaced by any other one around `γ t`: see `isLocallyLipschitzCurveOn_iff_extChartAt`.
-/
def IsLocallyLipschitzCurveOn (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
    MapsTo γ U (extChartAt I (γ t)).source ∧ LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U

/-- Unfolding of the definition of a locally Lipschitz curve. -/
theorem isLocallyLipschitzCurveOn_iff :
    IsLocallyLipschitzCurveOn I γ s ↔ ∀ t ∈ s, ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
      MapsTo γ U (extChartAt I (γ t)).source ∧ LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U :=
  Iff.rfl

/-- Every curve is locally Lipschitz on the empty set. -/
@[simp] theorem isLocallyLipschitzCurveOn_empty : IsLocallyLipschitzCurveOn I γ ∅ :=
  fun _ ↦ False.elim

/-- A one-point parameter set imposes no regularity requirement on the curve. -/
@[simp] theorem isLocallyLipschitzCurveOn_singleton : IsLocallyLipschitzCurveOn I γ {t} := by
  rintro u rfl
  refine ⟨{u}, self_mem_nhdsWithin, 0, ?_, ?_⟩
  · rintro _ rfl
    exact mem_extChartAt_source _
  · rintro _ rfl _ rfl
    simp

omit [ChartedSpace H M] in
/-- A curve that is Lipschitz near `t` in an extended chart is continuous at `t`. -/
private theorem continuousWithinAt_of_lipschitzOnWith {e : OpenPartialHomeomorph M H}
    (ht : t ∈ s) {U : Set ℝ} (hU : U ∈ 𝓝[s] t) {K : ℝ≥0}
    (hmaps : MapsTo γ U (e.extend I).source) (hK : LipschitzOnWith K (e.extend I ∘ γ) U) :
    ContinuousWithinAt γ s t := by
  rw [e.extend_source] at hmaps
  have htU := mem_of_mem_nhdsWithin ht hU
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hU
  exact (e.tendsto_extend_comp_iff (I := I) (g := γ)
    (eventually_mem_nhdsWithin.mono fun _ hr ↦ hmaps hr) (hmaps htU)).mp (hK.continuousOn t htU)

/-- A locally Lipschitz curve is continuous. -/
theorem IsLocallyLipschitzCurveOn.continuousOn (h : IsLocallyLipschitzCurveOn I γ s) :
    ContinuousOn γ s := fun t ht ↦ by
  obtain ⟨U, hU, K, hmaps, hK⟩ := h t ht
  exact continuousWithinAt_of_lipschitzOnWith (e := chartAt H (γ t)) ht hU hmaps hK

/-- Lipschitz continuity near a parameter passes between charts of the maximal `C¹` atlas. -/
private theorem exists_lipschitzOnWith_extend_of_mem_source {e f : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (hf : f ∈ IsManifold.maximalAtlas I 1 M)
    (ht : t ∈ s) (h : ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
      MapsTo γ U (e.extend I).source ∧ LipschitzOnWith K (e.extend I ∘ γ) U)
    (hy : γ t ∈ (f.extend I).source) :
    ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
      MapsTo γ U (f.extend I).source ∧ LipschitzOnWith K (f.extend I ∘ γ) U := by
  obtain ⟨U, hU, K, hmaps, hK⟩ := h
  have hx := hmaps (mem_of_mem_nhdsWithin ht hU)
  have hd : ContDiffWithinAt ℝ 1 (f.extend I ∘ (e.extend I).symm) (range I) (e.extend I (γ t)) :=
    I.contDiffWithinAt_extendCoordChange' he hf (by rwa [e.extend_source] at hx)
      (by rwa [f.extend_source] at hy)
  obtain ⟨L, V, hV, hL⟩ := hK.exists_lipschitzOnWith_comp_of_extend ht hU hmaps hd
  have hsource : γ ⁻¹' (f.extend I).source ∈ 𝓝[s] t :=
    continuousWithinAt_of_lipschitzOnWith ht hU hmaps hK (f.isOpen_extend_source.mem_nhds hy)
  exact ⟨V ∩ γ ⁻¹' (f.extend I).source, inter_mem hV hsource, L, fun _ hr ↦ hr.2,
    hL.mono inter_subset_left⟩

open IsManifold in
/-- It suffices to find one chart in the maximal `C¹` atlas near each parameter. -/
theorem isLocallyLipschitzCurveOn_iff_exists_mem_maximalAtlas [IsManifold I 1 M] :
    IsLocallyLipschitzCurveOn I γ s ↔
      ∀ t ∈ s, ∃ e ∈ maximalAtlas I 1 M, ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
        MapsTo γ U (e.extend I).source ∧ LipschitzOnWith K (e.extend I ∘ γ) U := by
  refine ⟨fun h t ht ↦ ⟨_, chart_mem_maximalAtlas (γ t), h t ht⟩, fun h t ht ↦ ?_⟩
  obtain ⟨e, he, h⟩ := h t ht
  exact exists_lipschitzOnWith_extend_of_mem_source he (chart_mem_maximalAtlas (γ t)) ht h
    (mem_extChartAt_source (γ t))

open IsManifold in
/-- In any chart of the maximal `C¹` atlas containing the image, the curve's coordinates are
locally Lipschitz. -/
theorem IsLocallyLipschitzCurveOn.locallyLipschitzOn_extend [IsManifold I 1 M]
    (h : IsLocallyLipschitzCurveOn I γ s) {e : OpenPartialHomeomorph M H}
    (he : e ∈ maximalAtlas I 1 M) (hm : MapsTo γ s e.source) :
    LocallyLipschitzOn s (e.extend I ∘ γ) := by
  intro t ht
  obtain ⟨U, hU, K, -, hK⟩ := exists_lipschitzOnWith_extend_of_mem_source
    (chart_mem_maximalAtlas (γ t)) he ht (h t ht) (by rw [e.extend_source]; exact hm ht)
  exact ⟨K, U, hU, hK⟩

/-- **Chart independence.** A curve is locally Lipschitz iff it is Lipschitz near each parameter
`t ∈ s` when read in the extended chart at a point `x t`, where `x t` is any point whose chart
contains `γ t`. -/
theorem isLocallyLipschitzCurveOn_iff_extChartAt [IsManifold I 1 M] {x : ℝ → M}
    (hx : ∀ t ∈ s, γ t ∈ (extChartAt I (x t)).source) :
    IsLocallyLipschitzCurveOn I γ s ↔ ∀ t ∈ s, ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
      MapsTo γ U (extChartAt I (x t)).source ∧ LipschitzOnWith K (extChartAt I (x t) ∘ γ) U :=
  ⟨fun h t ht ↦ exists_lipschitzOnWith_extend_of_mem_source
    (IsManifold.chart_mem_maximalAtlas (γ t)) (IsManifold.chart_mem_maximalAtlas (x t))
    ht (h t ht) (hx t ht), fun h ↦ isLocallyLipschitzCurveOn_iff_exists_mem_maximalAtlas.2
      fun t ht ↦ ⟨_, IsManifold.chart_mem_maximalAtlas (x t), h t ht⟩⟩

/-- In a normed space a curve is locally Lipschitz in the sense of manifolds iff it is locally
Lipschitz. -/
theorem isLocallyLipschitzCurveOn_modelSpace_iff {γ : ℝ → E} :
    IsLocallyLipschitzCurveOn 𝓘(ℝ, E) γ s ↔ LocallyLipschitzOn s γ := by
  simp only [IsLocallyLipschitzCurveOn, LocallyLipschitzOn, extChartAt_model_space_eq_id,
    PartialEquiv.refl_source, mapsTo_univ, true_and, PartialEquiv.refl_coe, Function.id_comp]
  exact forall₂_congr fun t _ ↦ ⟨fun ⟨U, hU, K, hK⟩ ↦ ⟨K, U, hU, hK⟩,
    fun ⟨K, U, hU, hK⟩ ↦ ⟨U, hU, K, hK⟩⟩

/-- A `C¹` curve on a convex set of parameters is locally Lipschitz. -/
theorem _root_.ContMDiffOn.isLocallyLipschitzCurveOn (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s)
    (hs : Convex ℝ s) : IsLocallyLipschitzCurveOn I γ s := fun t ht ↦ by
  obtain ⟨hcont, hd⟩ := contMDiffWithinAt_iff_target.1 (hγ t ht)
  obtain ⟨K, U, hU, hK⟩ := hd.contDiffWithinAt.exists_lipschitzOnWith hs
  exact ⟨U ∩ γ ⁻¹' (extChartAt I (γ t)).source,
    inter_mem hU (hcont (extChartAt_source_mem_nhds (γ t))), K, fun _ hr ↦ hr.2,
    hK.mono inter_subset_left⟩

namespace IsLocallyLipschitzCurveOn

/-- **Restriction** of a locally Lipschitz curve. -/
theorem mono (h : IsLocallyLipschitzCurveOn I γ s) (hus : u ⊆ s) :
    IsLocallyLipschitzCurveOn I γ u := fun t ht ↦
  (h t (hus ht)).imp fun _ hU ↦ ⟨nhdsWithin_mono t hus hU.1, hU.2⟩

/-- Local Lipschitz continuity on `s` only depends on the values of the curve on `s`. -/
theorem congr (h : IsLocallyLipschitzCurveOn I γ s) (he : EqOn δ γ s) :
    IsLocallyLipschitzCurveOn I δ s := fun t ht ↦ by
  obtain ⟨U, hU, K, hmaps, hK⟩ := h t ht
  refine ⟨U ∩ s, inter_mem hU self_mem_nhdsWithin, K, fun r hr ↦ ?_,
    (hK.mono inter_subset_left).congr fun r hr ↦ ?_⟩
  · rw [he hr.2, he ht]
    exact hmaps hr.1
  · simp only [Function.comp_apply, he hr.2, he ht]

/-- A curve that is locally Lipschitz on `[a, b]` and on `[b, c]` is locally Lipschitz on
`[a, c]`. -/
theorem trans (h : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (h' : IsLocallyLipschitzCurveOn I γ (Icc b c)) :
    IsLocallyLipschitzCurveOn I γ (Icc a c) := by
  intro t ht
  rcases lt_trichotomy t b with htb | rfl | hbt
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)]
        with r hr hrb using ⟨hr.1, (mem_Iio.1 hrb).le⟩
    exact (h t ⟨ht.1, htb.le⟩).imp fun _ hU ↦ ⟨nhdsWithin_le_of_mem hmem hU.1, hU.2⟩
  · have h₁ : t ∈ Icc a t := ⟨ht.1, le_rfl⟩
    have h₂ : t ∈ Icc t c := ⟨le_rfl, ht.2⟩
    obtain ⟨U, hU, K, hUmaps, hK⟩ := h t h₁
    obtain ⟨V, hV, L, hVmaps, hL⟩ := h' t h₂
    refine ⟨U ∩ Icc a t ∪ V ∩ Icc t c, ?_, max K L,
      (hUmaps.mono_left inter_subset_left).union (hVmaps.mono_left inter_subset_left),
      (hK.mono inter_subset_left).union_of_isGreatest_of_isLeast (hL.mono inter_subset_left)
        ⟨⟨mem_of_mem_nhdsWithin h₁ hU, h₁⟩, fun _ hr ↦ hr.2.2⟩
        ⟨⟨mem_of_mem_nhdsWithin h₂ hV, h₂⟩, fun _ hr ↦ hr.2.1⟩⟩
    rw [← Icc_union_Icc_eq_Icc ht.1 ht.2, nhdsWithin_union]
    exact union_mem_sup (inter_mem hU self_mem_nhdsWithin) (inter_mem hV self_mem_nhdsWithin)
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbt)]
        with r hr hrb using ⟨(mem_Ioi.1 hrb).le, hr.2⟩
    exact (h' t ⟨hbt.le, ht.2⟩).imp fun _ hU ↦ ⟨nhdsWithin_le_of_mem hmem hU.1, hU.2⟩

/-- **Concatenation** of two locally Lipschitz curves, the second starting where the first one
ends. -/
theorem if_le (hγ : IsLocallyLipschitzCurveOn I γ (Icc a b))
    (hδ : IsLocallyLipschitzCurveOn I δ (Icc b c)) (hb : γ b = δ b) :
    IsLocallyLipschitzCurveOn I (fun t ↦ if t ≤ b then γ t else δ t) (Icc a c) :=
  (hγ.congr fun _ ht ↦ ite_eq_left ht.2).trans
    (hδ.congr ((eqOn_ite_le_Ici hb).mono Icc_subset_Ici_self))

/-- **Changes of parameter.** The composition of a locally Lipschitz curve with a locally Lipschitz
function is a locally Lipschitz curve. -/
theorem comp (h : IsLocallyLipschitzCurveOn I γ s) (hφ : LocallyLipschitzOn u φ)
    (hmaps : MapsTo φ u s) : IsLocallyLipschitzCurveOn I (γ ∘ φ) u := fun t ht ↦ by
  obtain ⟨U, hU, K, hUmaps, hK⟩ := h (φ t) (hmaps ht)
  obtain ⟨L, V, hV, hL⟩ := hφ ht
  exact ⟨V ∩ φ ⁻¹' U, inter_mem hV ((hφ.continuousOn t ht).tendsto_nhdsWithin hmaps hU), K * L,
    fun _ hr ↦ hUmaps hr.2, hK.comp (hL.mono inter_subset_left) fun _ hr ↦ hr.2⟩

/-- The image of a locally Lipschitz curve under a `C¹` map is locally Lipschitz. -/
theorem map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (h : IsLocallyLipschitzCurveOn I γ s) (hf : ContMDiff I J 1 f) :
    IsLocallyLipschitzCurveOn J (f ∘ γ) s := fun t ht ↦ by
  obtain ⟨U, hU, K, hmaps, hK⟩ := h t ht
  obtain ⟨L, V, hV, hL⟩ := hK.exists_lipschitzOnWith_comp_of_extend (e := chartAt H (γ t))
    (f := extChartAt J (f (γ t)) ∘ f) ht hU hmaps (contMDiffAt_iff.1 (hf (γ t))).2
  have hsource : γ ⁻¹' (f ⁻¹' (extChartAt J (f (γ t))).source) ∈ 𝓝[s] t :=
    (h.continuousOn t ht) (hf.continuous.continuousAt (extChartAt_source_mem_nhds (f (γ t))))
  exact ⟨V ∩ γ ⁻¹' (f ⁻¹' (extChartAt J (f (γ t))).source), inter_mem hV hsource, L,
    fun _ hr ↦ hr.2, hL.mono inter_subset_left⟩

/-- **Rademacher's theorem for curves.** A locally Lipschitz curve in a finite-dimensional manifold
is differentiable within its set of parameters at almost every parameter. -/
theorem ae_mdifferentiableWithinAt [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (h : IsLocallyLipschitzCurveOn I γ s) :
    ∀ᵐ t, t ∈ s → MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun t ht ↦ ?_
  obtain ⟨hts, -⟩ := Classical.not_imp.1 ht
  obtain ⟨U, hU, K, hmaps, hK⟩ := h t hts
  obtain ⟨O, hO, htO, hOU⟩ := mem_nhdsWithin.1 hU
  -- On `O ∩ s` the chart reading of the curve is Lipschitz, so the Euclidean theorem applies.
  have hae : ∀ᵐ r, r ∈ O ∩ s → MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s r := by
    filter_upwards [(hK.mono hOU).ae_differentiableWithinAt_of_mem (μ := volume)] with r hr hmem
    refine (mdifferentiableWithinAt_iff_target_of_mem_source (y := γ t) ?_).2
      ⟨h.continuousOn r hmem.2, ((hr hmem).mono_of_mem_nhdsWithin ?_).mdifferentiableWithinAt⟩
    · simpa only [extChartAt_source] using hmaps (hOU hmem)
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hmem.1)) self_mem_nhdsWithin
  refine ⟨O ∩ {r | ¬(r ∈ s → MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s r)},
    inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds htO)) self_mem_nhdsWithin,
    measure_mono_null (fun r hr ↦ ?_) (ae_iff.1 hae)⟩
  obtain ⟨hrs, hrd⟩ := Classical.not_imp.1 hr.2
  exact fun hcon ↦ hrd (hcon ⟨hr.1, hrs⟩)

/-- **Rademacher's theorem for curves** on an interval, possibly open or unbounded. -/
theorem ae_mdifferentiableAt [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (h : IsLocallyLipschitzCurveOn I γ s) (hs : s.OrdConnected) :
    ∀ᵐ t ∂volume.restrict s, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [h.ae_mdifferentiableWithinAt, hs.convex.ae_mem_interior] with t ht hi hmem
  exact (ht hmem).mdifferentiableAt (mem_interior_iff_mem_nhds.mp (hi hmem))

end IsLocallyLipschitzCurveOn

/-- A piecewise `C^n` curve on `[a, b]`, `n ≠ 0`, is differentiable at almost every parameter: at
all but the finitely many breakpoints. -/
theorem IsPiecewiseContMDiffOn.ae_mdifferentiableAt {n : ℕ∞ω}
    (h : IsPiecewiseContMDiffOn I n γ a b) (hn : n ≠ 0) :
    ∀ᵐ t ∂volume.restrict (Icc a b), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  refine h.induction_on
    (P := fun u v ↦ ∀ᵐ t ∂volume.restrict (Icc u v), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (fun u v _ hγ ↦ ?_) fun u v w huv hvw h₁ h₂ ↦ ?_
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hγ.mdifferentiableOn hn t (Ioo_subset_Icc_self ht)).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  · rw [← Icc_union_Icc_eq_Icc huv.le hvw.le, ae_restrict_union_iff]
    exact ⟨h₁, h₂⟩

/-- **Piecewise `C¹` curves are locally Lipschitz.** -/
theorem IsPiecewiseContMDiffOn.isLocallyLipschitzCurveOn (h : IsPiecewiseContMDiffOn I 1 γ a b) :
    IsLocallyLipschitzCurveOn I γ (Icc a b) :=
  h.induction_on (P := fun u v ↦ IsLocallyLipschitzCurveOn I γ (Icc u v))
    (fun _ _ _ hγ ↦ hγ.isLocallyLipschitzCurveOn (convex_Icc _ _)) fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

end TauCeti.Manifold
