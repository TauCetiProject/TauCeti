/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.OrientedReparametrization
public import TauCeti.Geometry.Manifold.Lipschitz.Curve
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Convex.Measure
import TauCeti.Topology.Order.Interval.Basic

/-!
# Locally absolutely continuous curves in a manifold

A continuous curve `γ : ℝ → M` in a manifold is *locally absolutely continuous* on a set `s` of
parameters, `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn I γ s`, when near every
parameter `t ∈ s` its reading in the extended chart at `γ t` is locally absolutely continuous. No
distance on `M` is involved. On a `C¹` manifold the condition does not depend on the charts, because
the coordinate changes are locally Lipschitz, at boundary and corner points too. On every charted
space it is invariant under oriented reparametrizations.

The model space can be any real normed space. An absolutely continuous curve in an
infinite-dimensional space need not have a velocity anywhere; in finite dimensions it has one at
almost every parameter.

## Main definitions

* `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn I γ s`.

## Main results

* `TauCeti.Manifold.isLocallyAbsolutelyContinuousCurveOn_iff_extChartAt`: chart independence.
* `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn.mono`,
  `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn.if_le` and
  `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn.map`: restriction, concatenation
  and images.
* `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn.exists_Icc_mem_nhdsWithin`: compact
  parameter intervals on which the reading in a chart is absolutely continuous.
* `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn.of_forall_Icc`: local absolute continuity
  from the closed intervals with endpoints in the parameter set.
* `TauCeti.Manifold.isLocallyAbsolutelyContinuousCurveOn_modelSpace_iff`: in a normed space this is
  local absolute continuity.
* `TauCeti.Manifold.IsLocallyLipschitzCurveOn.isLocallyAbsolutelyContinuousCurveOn`: locally
  Lipschitz curves are locally absolutely continuous.
* `TauCeti.IsOrientedReparametrization.isLocallyAbsolutelyContinuousCurveOn_iff`: invariance under
  oriented reparametrizations.
* `TauCeti.Manifold.IsLocallyAbsolutelyContinuousCurveOn.ae_mdifferentiableAt`: differentiability
  almost everywhere in finite dimensions.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

namespace Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ δ : ℝ → M} {φ : ℝ → ℝ} {s u : Set ℝ} {b t : ℝ}

/-- A curve `γ` is *locally absolutely continuous* on a set `s` of parameters when it is continuous
on `s` and, near every `t ∈ s`, its reading in the extended chart at `γ t` is absolutely continuous
on every compact interval of parameters. On a `C¹` manifold, that is under `IsManifold I 1 M`, the
chart may be replaced by any other one around `γ t`: see
`isLocallyAbsolutelyContinuousCurveOn_iff_extChartAt`. -/
def IsLocallyAbsolutelyContinuousCurveOn (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (s : Set ℝ) :
    Prop :=
  ContinuousOn γ s ∧ ∀ t ∈ s, ∃ U ∈ 𝓝[s] t,
    LocallyAbsolutelyContinuousOn (extChartAt I (γ t) ∘ γ) U

/-- Unfolding of the definition of a locally absolutely continuous curve. -/
theorem isLocallyAbsolutelyContinuousCurveOn_iff :
    IsLocallyAbsolutelyContinuousCurveOn I γ s ↔ ContinuousOn γ s ∧ ∀ t ∈ s, ∃ U ∈ 𝓝[s] t,
      LocallyAbsolutelyContinuousOn (extChartAt I (γ t) ∘ γ) U :=
  Iff.rfl

/-- If the reading of `γ` in the chart at `x` is absolutely continuous near `t`, then so is `g ∘ γ`
for every map `g` on `M` whose reading in this chart is `C¹` within the range of the model. -/
private theorem exists_locallyAbsolutelyContinuousOn_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x : M} (hγ : ContinuousOn γ s) (ht : t ∈ s)
    (hx : γ t ∈ (extChartAt I x).source) {U : Set ℝ} (hU : U ∈ 𝓝[s] t)
    (hac : LocallyAbsolutelyContinuousOn (extChartAt I x ∘ γ) U) {g : M → F}
    (hg : ContDiffWithinAt ℝ 1 (g ∘ (extChartAt I x).symm) (range I) (extChartAt I x (γ t))) :
    ∃ V ∈ 𝓝[s] t, LocallyAbsolutelyContinuousOn (g ∘ γ) V := by
  obtain ⟨L, W, hW, hL⟩ := hg.exists_lipschitzOnWith I.convex_range
  have hcont : ContinuousWithinAt (extChartAt I x ∘ γ) s t :=
    (continuousAt_extChartAt' hx).comp_continuousWithinAt (hγ t ht)
  have hV : (extChartAt I x ∘ γ) ⁻¹' W ∈ 𝓝[s] t :=
    (tendsto_nhdsWithin_iff.2 ⟨hcont, .of_forall fun r ↦ by
      simp only [Function.comp_apply, extChartAt_coe, mem_range_self]⟩) hW
  have hsource : γ ⁻¹' (extChartAt I x).source ∈ 𝓝[s] t :=
    hγ t ht ((isOpen_extChartAt_source x).mem_nhds hx)
  have hcomp : LocallyAbsolutelyContinuousOn ((g ∘ (extChartAt I x).symm) ∘ extChartAt I x ∘ γ)
      (U ∩ (extChartAt I x ∘ γ) ⁻¹' W) := locallyAbsolutelyContinuousOn_iff.2 fun a b hab ↦
    hL.comp_absolutelyContinuousOnInterval (fun r hr ↦ (hab hr).2)
      (hac.on_uIcc (hab.trans inter_subset_left))
  refine ⟨U ∩ (extChartAt I x ∘ γ) ⁻¹' W ∩ γ ⁻¹' (extChartAt I x).source,
    inter_mem (inter_mem hU hV) hsource, (hcomp.mono inter_subset_left).congr fun r hr ↦ ?_⟩
  simp only [Function.comp_apply, (extChartAt I x).left_inv hr.2]

/-- Absolute continuity of a curve near a parameter passes from one extended chart to another. -/
private theorem exists_locallyAbsolutelyContinuousOn_extChartAt [IsManifold I 1 M] {x y : M}
    (hγ : ContinuousOn γ s) (ht : t ∈ s) (hx : γ t ∈ (extChartAt I x).source)
    (hy : γ t ∈ (extChartAt I y).source)
    (h : ∃ U ∈ 𝓝[s] t, LocallyAbsolutelyContinuousOn (extChartAt I x ∘ γ) U) :
    ∃ U ∈ 𝓝[s] t, LocallyAbsolutelyContinuousOn (extChartAt I y ∘ γ) U := by
  obtain ⟨U, hU, hac⟩ := h
  exact exists_locallyAbsolutelyContinuousOn_comp hγ ht hx hU hac
    (contDiffWithinAt_ext_coord_change (n := 1) y x
      ((extChartAt I x).mem_symm_trans_source hx hy))

/-- **Chart independence.** A curve is locally absolutely continuous iff it is continuous and, near
each parameter `t ∈ s`, absolutely continuous when read in the extended chart at `x t`, where `x t`
is any point whose chart contains `γ t`. -/
theorem isLocallyAbsolutelyContinuousCurveOn_iff_extChartAt [IsManifold I 1 M] {x : ℝ → M}
    (hx : ∀ t ∈ s, γ t ∈ (extChartAt I (x t)).source) :
    IsLocallyAbsolutelyContinuousCurveOn I γ s ↔ ContinuousOn γ s ∧ ∀ t ∈ s, ∃ U ∈ 𝓝[s] t,
      LocallyAbsolutelyContinuousOn (extChartAt I (x t) ∘ γ) U :=
  and_congr_right fun hγ ↦ forall₂_congr fun t ht ↦
    ⟨exists_locallyAbsolutelyContinuousOn_extChartAt hγ ht (mem_extChartAt_source (γ t)) (hx t ht),
      exists_locallyAbsolutelyContinuousOn_extChartAt hγ ht (hx t ht) (mem_extChartAt_source (γ t))⟩

/-- In a normed space a curve on an interval is locally absolutely continuous in the sense of
manifolds iff it is absolutely continuous on every compact subinterval. -/
theorem isLocallyAbsolutelyContinuousCurveOn_modelSpace_iff {γ : ℝ → E} (hs : s.OrdConnected) :
    IsLocallyAbsolutelyContinuousCurveOn 𝓘(ℝ, E) γ s ↔ LocallyAbsolutelyContinuousOn γ s := by
  simp only [isLocallyAbsolutelyContinuousCurveOn_iff, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp]
  exact ⟨fun h ↦ .of_forall_exists_mem_nhdsWithin h.2,
    fun h ↦ ⟨h.continuousOn hs, fun t _ ↦ ⟨s, self_mem_nhdsWithin, h⟩⟩⟩

/-- A locally Lipschitz curve is locally absolutely continuous. -/
theorem IsLocallyLipschitzCurveOn.isLocallyAbsolutelyContinuousCurveOn
    (h : IsLocallyLipschitzCurveOn I γ s) : IsLocallyAbsolutelyContinuousCurveOn I γ s := by
  refine ⟨h.continuousOn, fun t ht ↦ ?_⟩
  obtain ⟨U, hU, K, -, hK⟩ := isLocallyLipschitzCurveOn_iff.1 h t ht
  exact ⟨U, hU, locallyAbsolutelyContinuousOn_iff.2 fun a b hab ↦
    (hK.mono hab).absolutelyContinuousOnInterval⟩

/-- A `C¹` curve on an interval is locally absolutely continuous. -/
theorem _root_.ContMDiffOn.isLocallyAbsolutelyContinuousCurveOn
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) (hs : s.OrdConnected) :
    IsLocallyAbsolutelyContinuousCurveOn I γ s :=
  (hγ.isLocallyLipschitzCurveOn hs.convex).isLocallyAbsolutelyContinuousCurveOn

namespace IsLocallyAbsolutelyContinuousCurveOn

/-- A locally absolutely continuous curve is continuous. -/
theorem continuousOn (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) : ContinuousOn γ s := h.1

/-- **Restriction** of a locally absolutely continuous curve. -/
theorem mono (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hus : u ⊆ s) :
    IsLocallyAbsolutelyContinuousCurveOn I γ u :=
  ⟨h.1.mono hus, fun t ht ↦ (h.2 t (hus ht)).imp fun _ hU ↦ ⟨nhdsWithin_mono t hus hU.1, hU.2⟩⟩

/-- Let `W` be a neighbourhood of the point `γ t` of a locally absolutely continuous curve on an
interval `s`. Some compact interval contained in `s` is a neighbourhood of `t` within `s`, is mapped
by `γ` into `W` and into the domain of the chart at `γ t`, and the reading of `γ` in this chart is
absolutely continuous on it. -/
theorem exists_Icc_mem_nhdsWithin (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hs : s.OrdConnected) (ht : t ∈ s) {W : Set M} (hW : W ∈ 𝓝 (γ t)) :
    ∃ p q, t ∈ Icc p q ∧ Icc p q ∈ 𝓝[s] t ∧ Icc p q ⊆ s ∧
      MapsTo γ (Icc p q) (W ∩ (extChartAt I (γ t)).source) ∧
      AbsolutelyContinuousOnInterval (extChartAt I (γ t) ∘ γ) p q := by
  obtain ⟨U, hU, hac⟩ := h.2 t ht
  have hW' : γ ⁻¹' (W ∩ (extChartAt I (γ t)).source) ∈ 𝓝[s] t :=
    h.1 t ht (inter_mem hW (extChartAt_source_mem_nhds (γ t)))
  obtain ⟨O, hO, htO, hOs⟩ := mem_nhdsWithin.1 (inter_mem hU hW')
  obtain ⟨a, b, htab, hab, habO⟩ := exists_Icc_mem_subset_of_mem_nhds (hO.mem_nhds htO)
  obtain ⟨c, d, hcds, -, htcd, hcd⟩ := hs.exists_Icc_mem_nhdsWithin ht ht
  have hsub : Icc (a ⊔ c) (b ⊓ d) ⊆ O ∩ s := by
    rw [← Icc_inter_Icc]
    exact inter_subset_inter habO hcds
  have htpq : t ∈ Icc (a ⊔ c) (b ⊓ d) := ⟨sup_le htab.1 htcd.1, le_inf htab.2 htcd.2⟩
  refine ⟨a ⊔ c, b ⊓ d, htpq, ?_, hsub.trans inter_subset_right, fun r hr ↦ (hOs (hsub hr)).2,
    hac.on_uIcc ?_⟩
  · rw [← Icc_inter_Icc]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds hab) hcd
  · rw [uIcc_of_le (htpq.1.trans htpq.2)]
    exact fun r hr ↦ (hOs (hsub hr)).1

/-- A curve that is locally absolutely continuous on `[a, b]` for all `a < b` in a set `s` is
locally absolutely continuous on `s`. The set need not be an interval. -/
theorem of_forall_Icc
    (h : ∀ a ∈ s, ∀ b ∈ s, a < b → IsLocallyAbsolutelyContinuousCurveOn I γ (Icc a b)) :
    IsLocallyAbsolutelyContinuousCurveOn I γ s := by
  refine ⟨continuousOn_of_forall_Icc fun a ha b hb hab ↦ (h a ha b hb hab).1, fun t ht ↦ ?_⟩
  obtain ⟨c, hc, hct, hcs⟩ : ∃ c ∈ s, c ≤ t ∧ Ici c ∈ 𝓝[s] t := by
    by_cases hex : ∃ c ∈ s, c < t
    · obtain ⟨c, hc, hct⟩ := hex
      exact ⟨c, hc, hct.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hct)⟩
    · exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
        fun x hx ↦ not_lt.1 fun hxt ↦ hex ⟨x, hx, hxt⟩⟩
  obtain ⟨d, hd, htd, hds⟩ : ∃ d ∈ s, t ≤ d ∧ Iic d ∈ 𝓝[s] t := by
    by_cases hex : ∃ d ∈ s, t < d
    · obtain ⟨d, hd, htd⟩ := hex
      exact ⟨d, hd, htd.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htd)⟩
    · exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
        fun x hx ↦ not_lt.1 fun htx ↦ hex ⟨x, hx, htx⟩⟩
  have hnhds : Icc c d ∈ 𝓝[s] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem hcs hds
  rcases (hct.trans htd).eq_or_lt with rfl | hcd
  · refine ⟨Icc c c, hnhds, ?_⟩
    rw [← uIcc_of_le le_rfl, locallyAbsolutelyContinuousOn_uIcc_iff]
    -- On a single point every function is Lipschitz.
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) fun x hx y hy ↦ ?_
    rw [uIcc_self, mem_singleton_iff] at hx hy
    simp [hx, hy]
  · obtain ⟨U, hU, hac⟩ := (h c hc d hd hcd).2 t ⟨hct, htd⟩
    exact ⟨U, nhdsWithin_le_of_mem hnhds hU, hac⟩

/-- Local absolute continuity on `s` only depends on the values of the curve on `s`. -/
theorem congr (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (he : EqOn δ γ s) :
    IsLocallyAbsolutelyContinuousCurveOn I δ s := by
  refine ⟨h.1.congr he, fun t ht ↦ ?_⟩
  obtain ⟨U, hU, hac⟩ := h.2 t ht
  refine ⟨U ∩ s, inter_mem hU self_mem_nhdsWithin,
    (hac.mono inter_subset_left).congr fun r hr ↦ ?_⟩
  simp only [Function.comp_apply, he hr.2, he ht]

/-- A curve that is locally absolutely continuous on the parts of `s` on either side of a parameter
`b` is locally absolutely continuous on `s`. -/
theorem of_inter_Iic_of_inter_Ici (hl : IsLocallyAbsolutelyContinuousCurveOn I γ (s ∩ Iic b))
    (hr : IsLocallyAbsolutelyContinuousCurveOn I γ (s ∩ Ici b)) :
    IsLocallyAbsolutelyContinuousCurveOn I γ s := by
  have hunion : s = s ∩ Iic b ∪ s ∩ Ici b := by
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
  have hcont : ∀ t ∈ s, ContinuousWithinAt γ s t ∧ ∃ U ∈ 𝓝[s] t,
      LocallyAbsolutelyContinuousOn (extChartAt I (γ t) ∘ γ) U := by
    intro t ht
    rcases lt_trichotomy t b with htb | rfl | hbt
    · have hnhds : 𝓝[s ∩ Iic b] t = 𝓝[s] t :=
        nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htb))
      have htl : t ∈ s ∩ Iic b := ⟨ht, htb.le⟩
      exact ⟨(hl.1 t htl).mono_left hnhds.ge, hnhds ▸ hl.2 t htl⟩
    · have htl : t ∈ s ∩ Iic t := ⟨ht, mem_Iic.2 le_rfl⟩
      have htr : t ∈ s ∩ Ici t := ⟨ht, mem_Ici.2 le_rfl⟩
      obtain ⟨U, hU, hacU⟩ := hl.2 t htl
      obtain ⟨V, hV, hacV⟩ := hr.2 t htr
      refine ⟨hunion ▸ (hl.1 t htl).union (hr.1 t htr), U ∩ Iic t ∪ V ∩ Ici t, ?_, ?_⟩
      · rw [hunion, nhdsWithin_union]
        exact union_mem_sup (inter_mem hU (mem_of_superset self_mem_nhdsWithin inter_subset_right))
          (inter_mem hV (mem_of_superset self_mem_nhdsWithin inter_subset_right))
      · refine .of_inter_Iic_of_inter_Ici (b := t) (hacU.mono ?_) (hacV.mono ?_)
        · rintro r ⟨hr | hr, hrt⟩
          · exact hr.1
          · exact le_antisymm (mem_Iic.1 hrt) (mem_Ici.1 hr.2) ▸ mem_of_mem_nhdsWithin htl hU
        · rintro r ⟨hr | hr, hrt⟩
          · exact le_antisymm (mem_Iic.1 hr.2) (mem_Ici.1 hrt) ▸ mem_of_mem_nhdsWithin htr hV
          · exact hr.1
    · have hnhds : 𝓝[s ∩ Ici b] t = 𝓝[s] t :=
        nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hbt))
      have htr : t ∈ s ∩ Ici b := ⟨ht, hbt.le⟩
      exact ⟨(hr.1 t htr).mono_left hnhds.ge, hnhds ▸ hr.2 t htr⟩
  exact ⟨fun t ht ↦ (hcont t ht).1, fun t ht ↦ (hcont t ht).2⟩

/-- **Concatenation** of two locally absolutely continuous curves, the second starting where the
first one ends. -/
theorem if_le (hγ : IsLocallyAbsolutelyContinuousCurveOn I γ (s ∩ Iic b))
    (hδ : IsLocallyAbsolutelyContinuousCurveOn I δ (s ∩ Ici b)) (hb : γ b = δ b) :
    IsLocallyAbsolutelyContinuousCurveOn I (fun t ↦ if t ≤ b then γ t else δ t) s := by
  refine .of_inter_Iic_of_inter_Ici (b := b) (hγ.congr fun t ht ↦ ite_eq_left ht.2)
    (hδ.congr fun t ht ↦ ?_)
  rcases (mem_Ici.1 ht.2).eq_or_lt with rfl | hbt
  · simpa using hb
  · exact ite_eq_right hbt.not_ge

/-- **Changes of parameter.** The composition of a locally absolutely continuous curve with an
increasing, continuous, locally absolutely continuous function is a locally absolutely continuous
curve. -/
theorem comp_monotoneOn (h : IsLocallyAbsolutelyContinuousCurveOn I γ s)
    (hφ : LocallyAbsolutelyContinuousOn φ u) (hcont : ContinuousOn φ u) (hmono : MonotoneOn φ u)
    (hmaps : MapsTo φ u s) : IsLocallyAbsolutelyContinuousCurveOn I (γ ∘ φ) u := by
  refine ⟨h.1.comp hcont hmaps, fun t ht ↦ ?_⟩
  obtain ⟨U, hU, hac⟩ := h.2 (φ t) (hmaps ht)
  refine ⟨u ∩ φ ⁻¹' U, inter_mem self_mem_nhdsWithin ((hcont t ht).tendsto_nhdsWithin hmaps hU), ?_⟩
  exact hac.comp_monotoneOn (hφ.mono inter_subset_left) (hmono.mono inter_subset_left)
    fun _ hr ↦ hr.2

/-- The image of a locally absolutely continuous curve under a map that is `C¹` at the points of
the curve is locally absolutely continuous. -/
theorem map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hf : ∀ t ∈ s, ContMDiffAt I J 1 f (γ t)) :
    IsLocallyAbsolutelyContinuousCurveOn J (f ∘ γ) s := by
  refine ⟨fun t ht ↦ (hf t ht).continuousAt.comp_continuousWithinAt (h.1 t ht), fun t ht ↦ ?_⟩
  obtain ⟨U, hU, hac⟩ := h.2 t ht
  exact exists_locallyAbsolutelyContinuousOn_comp (g := extChartAt J (f (γ t)) ∘ f) h.1 ht
    (mem_extChartAt_source (γ t)) hU hac (contMDiffAt_iff.1 (hf t ht)).2

/-- **Velocities.** A locally absolutely continuous curve on an interval in a finite-dimensional
manifold is differentiable at almost every parameter. -/
theorem ae_mdifferentiableAt [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (h : IsLocallyAbsolutelyContinuousCurveOn I γ s) (hs : s.OrdConnected) :
    ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
  have hne : ∀ᵐ t, t ∈ s → s ∈ 𝓝 t :=
    hs.convex.ae_mem_interior.mono fun _ ht hts ↦ mem_interior_iff_mem_nhds.1 (ht hts)
  have hint : ∀ᵐ t, s ∈ 𝓝 t → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun t ht ↦ ?_
    obtain ⟨hts, -⟩ := Classical.not_imp.1 ht
    obtain ⟨U, hU, hac⟩ := h.2 t (mem_of_mem_nhds hts)
    rw [nhdsWithin_eq_nhds.2 hts] at hU
    have hsource : γ ⁻¹' (extChartAt I (γ t)).source ∈ 𝓝 t :=
      (h.1.continuousAt hts) (extChartAt_source_mem_nhds (γ t))
    obtain ⟨a, b, htab, hnhds, hsub⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (inter_mem hU (inter_mem hsource hts))
    have hab : a ≤ b := htab.1.trans htab.2
    -- On `[a, b]` the chart reading is absolutely continuous in a finite-dimensional space.
    have hae := (hac.on_uIcc (a := a) (b := b) (by
      rw [uIcc_of_le hab]
      exact hsub.trans inter_subset_left)).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rw [uIcc_of_le hab] at hae
    refine ⟨Icc a b ∩ {r | ¬(s ∈ 𝓝 r → MDifferentiableAt 𝓘(ℝ, ℝ) I γ r)},
      inter_mem (mem_nhdsWithin_of_mem_nhds hnhds) self_mem_nhdsWithin, ?_⟩
    refine measure_mono_null (fun r hr ↦ ?_) (ae_iff.1 hae)
    refine fun hcon ↦ ?_
    obtain ⟨hrs, hrd⟩ := Classical.not_imp.1 hr.2
    refine hrd ((mdifferentiableAt_iff_target_of_mem_source (y := γ t) ?_).2
      ⟨h.1.continuousAt hrs, (hcon hr.1).mdifferentiableAt⟩)
    rw [← extChartAt_source I]
    exact (hsub hr.1).2.1
  filter_upwards [hne, hint] with t h₁ h₂ hts using h₂ (h₁ hts)

end IsLocallyAbsolutelyContinuousCurveOn

end Manifold

/-- **Invariance.** Local absolute continuity of a curve is invariant under oriented
reparametrizations. -/
theorem IsOrientedReparametrization.isLocallyAbsolutelyContinuousCurveOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ δ : ℝ → M} {s t : Set ℝ}
    (h : IsOrientedReparametrization γ s δ t) :
    Manifold.IsLocallyAbsolutelyContinuousCurveOn I γ s ↔
      Manifold.IsLocallyAbsolutelyContinuousCurveOn I δ t := by
  have key : ∀ {γ δ : ℝ → M} {s t : Set ℝ}, IsOrientedReparametrization γ s δ t →
      Manifold.IsLocallyAbsolutelyContinuousCurveOn I δ t →
        Manifold.IsLocallyAbsolutelyContinuousCurveOn I γ s := by
    intro γ δ s t h hδ
    obtain ⟨φ, hφ, heq⟩ := isOrientedReparametrization_iff.1 h
    exact (hδ.comp_monotoneOn hφ.locallyAbsolutelyContinuousOn hφ.continuousOn
      hφ.strictMonoOn.monotoneOn hφ.mapsTo).congr heq
  exact ⟨key h.symm, key h⟩

end TauCeti
