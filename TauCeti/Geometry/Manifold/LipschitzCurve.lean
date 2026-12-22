/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.PiecewisePath
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Locally Lipschitz curves in a manifold

A curve `γ : ℝ → M` in a manifold is *locally Lipschitz* on a set `s` of parameters,
`IsLocallyLipschitzCurveOn I γ s`, when near every parameter `t ∈ s` it stays in the extended chart
at `γ t` and is Lipschitz there when read in that chart. No distance on `M` is involved. The
definition does not depend on the charts, because the coordinate changes of a `C¹` manifold are
locally Lipschitz, at boundary and corner points too. For the distance of a continuous Riemannian
metric it is local Lipschitz continuity in the usual sense.

Locally Lipschitz curves are closed under restriction, concatenation, locally Lipschitz changes of
parameter and composition with `C¹` maps, and piecewise `C¹` curves are locally Lipschitz. In a
finite-dimensional manifold they are differentiable at almost every parameter, by Rademacher's
theorem.

## Main definitions

* `TauCeti.Manifold.IsLocallyLipschitzCurveOn I γ s`: `γ` is locally Lipschitz on `s`.

## Main results

* `TauCeti.Manifold.isLocallyLipschitzCurveOn_iff_extChartAt`: chart independence.
* `TauCeti.Manifold.isLocallyLipschitzCurveOn_iff_locallyLipschitzOn`: on a Riemannian manifold,
  comparison with local Lipschitz continuity for the Riemannian distance.
* `TauCeti.Manifold.IsLocallyLipschitzCurveOn.trans`,
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.if_le`,
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.comp` and
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.map`: concatenation, changes of parameter and images.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.isLocallyLipschitzCurveOn`: piecewise `C¹` curves are
  locally Lipschitz.
* `TauCeti.Manifold.IsLocallyLipschitzCurveOn.ae_mdifferentiableWithinAt` and
  `TauCeti.Manifold.IsLocallyLipschitzCurveOn.ae_mdifferentiableAt_Icc`: Rademacher's theorem.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

section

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

/-- A function equal on a set to a Lipschitz function is Lipschitz there. -/
private theorem lipschitzOnWith_congr {F : Type*} [PseudoEMetricSpace F] {f g : ℝ → F} {K : ℝ≥0}
    (h : LipschitzOnWith K f s) (he : EqOn g f s) : LipschitzOnWith K g s := fun x hx y hy ↦ by
  rw [he hx, he hy]
  exact h hx hy

/-- A curve that is Lipschitz near `t` in an extended chart is continuous at `t`. -/
private theorem continuousWithinAt_of_lipschitzOnWith {x : M} (ht : t ∈ s) {U : Set ℝ}
    (hU : U ∈ 𝓝[s] t) {K : ℝ≥0} (hmaps : MapsTo γ U (extChartAt I x).source)
    (hK : LipschitzOnWith K (extChartAt I x ∘ γ) U) : ContinuousWithinAt γ s t := by
  have htU := mem_of_mem_nhdsWithin ht hU
  have h : ContinuousWithinAt ((extChartAt I x).symm ∘ extChartAt I x ∘ γ) U t :=
    ContinuousAt.comp_continuousWithinAt (f := extChartAt I x ∘ γ)
      (continuousAt_extChartAt_symm'' ((extChartAt I x).map_source (hmaps htU)))
      (hK.continuousOn t htU)
  exact (h.congr (fun r hr ↦ ((extChartAt I x).left_inv (hmaps hr)).symm)
    ((extChartAt I x).left_inv (hmaps htU)).symm).mono_of_mem_nhdsWithin hU

/-- A locally Lipschitz curve is continuous. -/
theorem IsLocallyLipschitzCurveOn.continuousOn (h : IsLocallyLipschitzCurveOn I γ s) :
    ContinuousOn γ s := fun t ht ↦ by
  obtain ⟨U, hU, K, hmaps, hK⟩ := h t ht
  exact continuousWithinAt_of_lipschitzOnWith ht hU hmaps hK

/-- If `γ` is Lipschitz near `t` in the chart at `x`, then the composition of its reading in that
chart with a map `e` that is `C¹` within the range of the model is Lipschitz near `t`. -/
private theorem exists_lipschitzOnWith_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : M} (ht : t ∈ s) {U : Set ℝ} (hU : U ∈ 𝓝[s] t) {K : ℝ≥0}
    (hK : LipschitzOnWith K (extChartAt I x ∘ γ) U) {e : E → F}
    (he : ContDiffWithinAt ℝ 1 e (range I) (extChartAt I x (γ t))) :
    ∃ V ∈ 𝓝[s] t, V ⊆ U ∧ ∃ L : ℝ≥0, LipschitzOnWith L (e ∘ extChartAt I x ∘ γ) V := by
  obtain ⟨L, W, hW, hL⟩ := he.exists_lipschitzOnWith I.convex_range
  have hcont : ContinuousWithinAt (extChartAt I x ∘ γ) s t :=
    (hK.continuousOn t (mem_of_mem_nhdsWithin ht hU)).mono_of_mem_nhdsWithin hU
  have hV : (extChartAt I x ∘ γ) ⁻¹' W ∈ 𝓝[s] t :=
    (tendsto_nhdsWithin_iff.2 ⟨hcont, .of_forall fun r ↦ by
      simp only [Function.comp_apply, extChartAt_coe, mem_range_self]⟩) hW
  exact ⟨U ∩ (extChartAt I x ∘ γ) ⁻¹' W, inter_mem hU hV, inter_subset_left, L * K,
    hL.comp (hK.mono inter_subset_left) fun _ hr ↦ hr.2⟩

/-- Lipschitz continuity of a curve near a parameter passes from one extended chart to another. -/
private theorem exists_lipschitzOnWith_extChartAt_of_mem_source [IsManifold I 1 M] {x y : M}
    (ht : t ∈ s) (h : ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
      MapsTo γ U (extChartAt I x).source ∧ LipschitzOnWith K (extChartAt I x ∘ γ) U)
    (hy : γ t ∈ (extChartAt I y).source) :
    ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
      MapsTo γ U (extChartAt I y).source ∧ LipschitzOnWith K (extChartAt I y ∘ γ) U := by
  obtain ⟨U, hU, K, hmaps, hK⟩ := h
  have hx := hmaps (mem_of_mem_nhdsWithin ht hU)
  obtain ⟨V, hV, hVU, L, hL⟩ := exists_lipschitzOnWith_comp ht hU hK
    (contDiffWithinAt_ext_coord_change (n := 1) y x
      ((extChartAt I x).mem_symm_trans_source hx hy))
  have hsource : γ ⁻¹' (extChartAt I y).source ∈ 𝓝[s] t :=
    continuousWithinAt_of_lipschitzOnWith ht hU hmaps hK
      ((isOpen_extChartAt_source y).mem_nhds hy)
  refine ⟨V ∩ γ ⁻¹' (extChartAt I y).source, inter_mem hV hsource, L, fun _ hr ↦ hr.2,
    lipschitzOnWith_congr (hL.mono inter_subset_left) fun r hr ↦ ?_⟩
  simp only [Function.comp_apply, (extChartAt I x).left_inv (hmaps (hVU hr.1))]

/-- **Chart independence.** A curve is locally Lipschitz iff it is Lipschitz near each parameter
`t ∈ s` when read in the extended chart at a point `x t`, where `x t` is any point whose chart
contains `γ t`. -/
theorem isLocallyLipschitzCurveOn_iff_extChartAt [IsManifold I 1 M] {x : ℝ → M}
    (hx : ∀ t ∈ s, γ t ∈ (extChartAt I (x t)).source) :
    IsLocallyLipschitzCurveOn I γ s ↔ ∀ t ∈ s, ∃ U ∈ 𝓝[s] t, ∃ K : ℝ≥0,
      MapsTo γ U (extChartAt I (x t)).source ∧ LipschitzOnWith K (extChartAt I (x t) ∘ γ) U :=
  ⟨fun h t ht ↦ exists_lipschitzOnWith_extChartAt_of_mem_source ht (h t ht) (hx t ht),
    fun h t ht ↦ exists_lipschitzOnWith_extChartAt_of_mem_source ht (h t ht)
      (mem_extChartAt_source (γ t))⟩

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

/-- Two functions that are Lipschitz on sets lying on either side of a common point are Lipschitz on
the union. -/
private theorem lipschitzOnWith_union {F : Type*} [PseudoEMetricSpace F] {f : ℝ → F} {K L : ℝ≥0}
    (hs : LipschitzOnWith K f s) (hu : LipschitzOnWith L f u) (hbs : IsGreatest s b)
    (hbu : IsLeast u b) : LipschitzOnWith (max K L) f (s ∪ u) := by
  have key : ∀ x ∈ s, ∀ y ∈ u, edist (f x) (f y) ≤ (max K L : ℝ≥0) * edist x y := by
    intro x hx y hy
    have hxb := hbs.2 hx
    have hby := hbu.2 hy
    calc edist (f x) (f y) ≤ edist (f x) (f b) + edist (f b) (f y) := edist_triangle _ _ _
      _ ≤ (max K L : ℝ≥0) * edist x b + (max K L : ℝ≥0) * edist b y :=
        add_le_add ((hs hx hbs.1).trans (by gcongr; exact le_max_left K L))
          ((hu hbu.1 hy).trans (by gcongr; exact le_max_right K L))
      _ = (max K L : ℝ≥0) * edist x y := by
        rw [← mul_add, edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg
          dist_nonneg, Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        congr 2
        ring
  rintro x (hx | hx) y (hy | hy)
  · exact (hs hx hy).trans (by gcongr; exact le_max_left K L)
  · exact key x hx y hy
  · rw [edist_comm, edist_comm x]
    exact key y hy x hx
  · exact (hu hx hy).trans (by gcongr; exact le_max_right K L)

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
    lipschitzOnWith_congr (hK.mono inter_subset_left) fun r hr ↦ ?_⟩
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
      lipschitzOnWith_union (hK.mono inter_subset_left) (hL.mono inter_subset_left)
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
  (hγ.congr fun _ ht ↦ ite_eq_left ht.2).trans <| hδ.congr fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hbt
    · simpa using hb
    · exact ite_eq_right hbt.not_ge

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
  obtain ⟨V, hV, hVU, L, hL⟩ := exists_lipschitzOnWith_comp ht hU hK
    (contMDiffAt_iff.1 (hf (γ t))).2
  have hsource : γ ⁻¹' (f ⁻¹' (extChartAt J (f (γ t))).source) ∈ 𝓝[s] t :=
    (h.continuousOn t ht) (hf.continuous.continuousAt (extChartAt_source_mem_nhds (f (γ t))))
  refine ⟨V ∩ γ ⁻¹' (f ⁻¹' (extChartAt J (f (γ t))).source), inter_mem hV hsource, L,
    fun _ hr ↦ hr.2, lipschitzOnWith_congr (hL.mono inter_subset_left) fun r hr ↦ ?_⟩
  simp only [Function.comp_apply, (extChartAt I (γ t)).left_inv (hmaps (hVU hr.1))]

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

/-- **Rademacher's theorem for curves** on a compact interval. -/
theorem ae_mdifferentiableAt_Icc [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (h : IsLocallyLipschitzCurveOn I γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h.ae_mdifferentiableWithinAt] with t ht hmem
  exact (ht (Ioo_subset_Icc_self hmem)).mdifferentiableAt (Icc_mem_nhds hmem.1 hmem.2)

end IsLocallyLipschitzCurveOn

/-- **Piecewise `C¹` curves are locally Lipschitz.** -/
theorem IsPiecewiseContMDiffOn.isLocallyLipschitzCurveOn (h : IsPiecewiseContMDiffOn I 1 γ a b) :
    IsLocallyLipschitzCurveOn I γ (Icc a b) :=
  h.induction_on (P := fun u v ↦ IsLocallyLipschitzCurveOn I γ (Icc u v))
    (fun _ _ _ hγ ↦ hγ.isLocallyLipschitzCurveOn (convex_Icc _ _)) fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂

end

/-! ### Comparison with the Riemannian distance -/

section Riemannian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ}

/-- **Comparison with the Riemannian distance.** On a manifold whose extended distance is the
Riemannian distance of a continuous Riemannian metric, a curve is locally Lipschitz in charts iff it
is locally Lipschitz for that distance. Boundary and corners are allowed. -/
theorem isLocallyLipschitzCurveOn_iff_locallyLipschitzOn :
    IsLocallyLipschitzCurveOn I γ s ↔ LocallyLipschitzOn s γ := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨U, hU, K, -, hK⟩ := h t ht
    obtain ⟨W, hW, htW, hle⟩ :=
      exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := I) (γ t) one_lt_two
    let A := (trivializationAt E (fun w : M ↦ TangentSpace I w) (γ t)).symmL ℝ (γ t)
    have hA := A.lipschitzWith.comp_lipschitzOnWith hK
    refine ⟨2 * (‖A‖₊ * K), U ∩ γ ⁻¹' W,
      inter_mem hU (h.continuousOn t ht (hW.mem_nhds htW)), fun x hx y hy ↦ ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hle _ hx.2 _ hy.2).trans (by gcongr; exact hA hx.1 hy.1)
  · obtain ⟨W, hW, htW, C, hC⟩ := exists_open_lipschitzOnWith_extChartAt (I := I) (γ t)
    obtain ⟨K, U, hU, hK⟩ := h ht
    have hsource := h.continuousOn t ht
      (inter_mem (hW.mem_nhds htW) (extChartAt_source_mem_nhds (I := I) (γ t)))
    exact ⟨U ∩ γ ⁻¹' (W ∩ (extChartAt I (γ t)).source), inter_mem hU hsource, C * K,
      fun _ hr ↦ hr.2.2, hC.comp (hK.mono inter_subset_left) fun _ hr ↦ hr.2.1⟩

end Riemannian

end TauCeti.Manifold
