/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.WarsawCircle.Basic
public import TauCeti.Topology.Dendrite.Basic
import TauCeti.Topology.Connected.Unicoherent.Basic
import TauCeti.Topology.JordanCurve.Separation

/-!
# The closed topologist's sine curve is not a dendrite

The closed topologist's sine curve `TauCeti.warsawCircleSineCurve` is the closure of the graph of
`sin x⁻¹` for `0 < x ≤ 1`. It is compact, connected and metrizable, the intersection of any two
closed preconnected subsets is preconnected, and any two arcs in it with the same ends are equal. So
it has both properties that characterise the dendrites among the compact, connected, locally
connected, metrizable spaces, in `TauCeti.dendriteSpace_iff_forall_isClosed_isPreconnected_inter`
and `TauCeti.dendriteSpace_iff_forall_isArcBetween_eq`. But it is not locally connected, and so not
a dendrite: local connectedness cannot be dropped in these theorems.

The reason is that a closed connected subset with a point off the limit segment `{0} × [-1, 1]` is
the preimage of an interval under the projection to the first coordinate: if it contains one point
of the limit segment, it contains the whole segment.

## Main results

* `TauCeti.Examples.SineCurve.isPreconnected_inter`: in the closed sine curve, the intersection of
  two closed preconnected sets is preconnected.
* `TauCeti.Examples.SineCurve.not_isJordanCurve`: the closed sine curve contains no Jordan curve.
* `TauCeti.Examples.SineCurve.not_locallyConnectedSpace`: it is not locally connected.
-/

public section

open Set Topology

namespace TauCeti.Examples.SineCurve

variable {p q : warsawCircleSineCurve} {s t : Set warsawCircleSineCurve}

/-- The projection of the closed sine curve to the first coordinate is continuous. -/
private theorem continuous_fst_val :
    Continuous fun p : warsawCircleSineCurve ↦ p.val.fst := by fun_prop

/-- The first coordinate of a point of the closed sine curve is not negative. -/
private theorem fst_nonneg (p : warsawCircleSineCurve) : 0 ≤ p.val.fst :=
  (warsawCircleSet_subset_box (mem_warsawCircleSet_iff.2 (.inl p.property))).left.left

/-- A point of the closed sine curve off the limit segment is determined by its first
coordinate. -/
private theorem eq_of_fst_eq (hp : p.val.fst ≠ 0) (h : p.val.fst = q.val.fst) : p = q := by
  have key {r : warsawCircleSineCurve} (hr : r.val.fst ≠ 0) :
      r.val.snd = Real.sin r.val.fst⁻¹ :=
    (mem_warsawCircleSineGraph_iff.1 <| (mem_warsawCircleSineCurve_iff.1 r.property).resolve_left
      fun hs ↦ hr (mem_warsawCircleLimitSegment_iff.1 hs).left).right
  exact Subtype.ext (Prod.ext h (by rw [key hp, key (h ▸ hp), h]))

/-- The second coordinate of a point of the closed sine curve lies in `[-1, 1]`. -/
private theorem snd_mem_Icc (p : warsawCircleSineCurve) : p.val.snd ∈ Icc (-1) 1 := by
  obtain h | h := mem_warsawCircleSineCurve_iff.1 p.property
  · exact (mem_warsawCircleLimitSegment_iff.1 h).right
  · exact (mem_warsawCircleSineGraph_iff.1 h).right ▸ Real.sin_mem_Icc _

/-- A closed preconnected subset of the closed sine curve that has a point `p` off the limit segment
is a union of fibres of the projection to the first coordinate. -/
private theorem mem_of_fst_eq (hs : IsClosed s) (hsc : IsPreconnected s) (hp : p ∈ s)
    (hp₀ : p.val.fst ≠ 0) {r : warsawCircleSineCurve} (hq : q ∈ s)
    (h : r.val.fst = q.val.fst) : r ∈ s := by
  obtain hr | hr := ne_or_eq r.val.fst 0
  · exact eq_of_fst_eq hr h ▸ hq
  -- the graph takes the height of `r` at points of `s` arbitrarily near the limit segment
  refine (Metric.mem_of_closed' hs).2 fun ε hε ↦ ?_
  obtain ⟨x, ⟨hx₀, hx⟩, hxg⟩ := exists_mem_Ioc_warsawCircleSineGraph
    (snd_mem_Icc r) (lt_min (half_pos hε) ((fst_nonneg p).lt_of_ne' hp₀))
  obtain ⟨u, hu, hux⟩ := hsc.intermediate_value hq hp continuous_fst_val.continuousOn
    ⟨(h.symm.trans hr).trans_le hx₀.le, hx.trans (min_le_right _ _)⟩
  refine ⟨u, hu, ?_⟩
  dsimp only at hux
  rw [eq_of_fst_eq (q := ⟨_, mem_warsawCircleSineCurve_iff.2 (.inr hxg)⟩) (hux ▸ hx₀.ne') hux]
  simpa [Subtype.dist_eq, Prod.dist_eq, hr, abs_of_pos hx₀, hε] using
    (hx.trans (min_le_left _ _)).trans_lt (half_lt_self hε)

/-- The fibres of the projection of the closed sine curve to the first coordinate are
preconnected. -/
private theorem isPreconnected_preimage_singleton (x : ℝ) :
    IsPreconnected ((fun p : warsawCircleSineCurve ↦ p.val.fst) ⁻¹' {x}) := by
  obtain rfl | hx := eq_or_ne x 0
  · have h : Subtype.val '' ((fun p : warsawCircleSineCurve ↦ p.val.fst) ⁻¹' {0}) =
        {0} ×ˢ Icc (-1) 1 := by
      ext r
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      grind [mem_warsawCircleSineCurve_iff, mem_warsawCircleSineGraph_iff,
        mem_warsawCircleLimitSegment_iff]
    rw [← IsInducing.subtypeVal.isPreconnected_image, h]
    exact isPreconnected_singleton.prod isPreconnected_Icc
  · exact Subsingleton.isPreconnected fun p hp q hq ↦
      eq_of_fst_eq (ne_of_eq_of_ne hp hx) (hp.trans hq.symm)

/-- The closed sine curve is compact. -/
private theorem compactSpace : CompactSpace warsawCircleSineCurve :=
  isCompact_iff_compactSpace.1 <| isCompact_warsawCircleSet.of_isClosed_subset
    isClosed_warsawCircleSineCurve (warsawCircleSet_eq_union ▸ subset_union_left)

/-- A preconnected subset of the limit segment and a closed preconnected set have a preconnected
intersection. -/
private theorem isPreconnected_inter_of_fst_eq_zero (hs : IsPreconnected s) (ht : IsClosed t)
    (htc : IsPreconnected t) (hs₀ : ∀ p ∈ s, p.val.fst = 0) : IsPreconnected (s ∩ t) := by
  by_cases! ht₀ : ∀ p ∈ t, p.val.fst = 0
  · -- both sets are intervals in the limit segment, which the map `k` parametrises
    have h₁ : (-1 : ℝ) ≤ 1 := by norm_num
    let g : warsawCircleSineCurve → ℝ := fun p ↦ p.val.snd
    have hg : Continuous g := by fun_prop
    let k : ℝ → warsawCircleSineCurve := fun y ↦
      ⟨(0, projIcc (-1) 1 h₁ y), mem_warsawCircleSineCurve_iff.2 <| .inl <|
        mem_warsawCircleLimitSegment_iff.2 ⟨rfl, Subtype.property _⟩⟩
    have hk : Continuous k := by fun_prop
    have hkg {p : warsawCircleSineCurve} (hp : p.val.fst = 0) : k (g p) = p :=
      Subtype.ext <| Prod.ext hp.symm <|
        congrArg Subtype.val (projIcc_of_mem h₁ (snd_mem_Icc p))
    have h : k '' (g '' s ∩ g '' t) = s ∩ t := by
      refine Subset.antisymm ?_ fun p hp ↦
        ⟨g p, ⟨mem_image_of_mem g hp.left, mem_image_of_mem g hp.right⟩, hkg (hs₀ p hp.left)⟩
      rintro _ ⟨_, ⟨⟨p, hp, rfl⟩, q, hq, hqp⟩, rfl⟩
      exact ⟨(hkg (hs₀ p hp)).symm ▸ hp, hqp ▸ (hkg (ht₀ q hq)).symm ▸ hq⟩
    rw [← h]
    exact ((hs.image g hg.continuousOn).ordConnected.inter
      (htc.image g hg.continuousOn).ordConnected).isPreconnected.image k hk.continuousOn
  · obtain ⟨q, hq, hq₀⟩ := ht₀
    obtain hst | ⟨r, hrs, hrt⟩ := (s ∩ t).eq_empty_or_nonempty
    · exact hst ▸ isPreconnected_empty
    · -- the limit segment meets `t`, so it lies in `t`
      rwa [inter_eq_left.2 fun p hp ↦
        mem_of_fst_eq ht htc hq hq₀ hrt ((hs₀ p hp).trans (hs₀ r hrs).symm)]

/-- In the closed sine curve, the intersection of two closed preconnected sets is preconnected. -/
theorem isPreconnected_inter (hs : IsClosed s) (ht : IsClosed t) (hsc : IsPreconnected s)
    (htc : IsPreconnected t) : IsPreconnected (s ∩ t) := by
  by_cases! hs₀ : ∀ p ∈ s, p.val.fst = 0
  · exact isPreconnected_inter_of_fst_eq_zero hsc ht htc hs₀
  by_cases! ht₀ : ∀ p ∈ t, p.val.fst = 0
  · exact inter_comm s t ▸ isPreconnected_inter_of_fst_eq_zero htc hs hsc ht₀
  obtain ⟨p, hp, hp₀⟩ := hs₀
  obtain ⟨q, hq, hq₀⟩ := ht₀
  have := compactSpace
  let f : warsawCircleSineCurve → ℝ := fun p ↦ p.val.fst
  have hf : Continuous f := continuous_fst_val
  -- both sets are preimages of intervals under the projection
  have h : f ⁻¹' (f '' s ∩ f '' t) = s ∩ t := by
    refine Subset.antisymm ?_ fun a ha ↦
      ⟨mem_image_of_mem f ha.left, mem_image_of_mem f ha.right⟩
    rintro a ⟨⟨b, hb, hba⟩, c, hc, hca⟩
    exact ⟨mem_of_fst_eq hs hsc hp hp₀ hb hba.symm, mem_of_fst_eq ht htc hq hq₀ hc hca.symm⟩
  rw [← h]
  obtain hst | hst := (f '' s ∩ f '' t).eq_empty_or_nonempty
  · rw [hst, preimage_empty]
    exact isPreconnected_empty
  exact (hf.isClosedMap.isConnected_preimage hf (fun x _ ↦ isPreconnected_preimage_singleton x)
    ⟨hst, ((hsc.image f hf.continuousOn).ordConnected.inter
      (htc.image f hf.continuousOn).ordConnected).isPreconnected⟩
    (inter_subset_left.trans (image_subset_range f s))).isPreconnected

/-- The closed sine curve contains no Jordan curve. -/
theorem not_isJordanCurve (C : Set warsawCircleSineCurve) : ¬ IsJordanCurve C :=
  not_isJordanCurve_of_forall_isPreconnected_inter (fun _ _ ↦ isPreconnected_inter) C

/-- Every nonempty closed connected subset of the closed sine curve is unicoherent. -/
example (hs : IsClosed s) (hsc : IsConnected s) : UnicoherentSpace s :=
  forall_isPreconnected_inter_iff_forall_unicoherentSpace.1 (fun _ _ ↦ isPreconnected_inter) hs hsc

/-- The closed sine curve is not locally connected. -/
theorem not_locallyConnectedSpace : ¬ LocallyConnectedSpace warsawCircleSineCurve := by
  intro _
  -- the limit segment contains the points `a` and `b` of height `1` and `-1`
  have hmem {y : ℝ} (hy : y ∈ Icc (-1) 1) : ((0, y) : ℝ × ℝ) ∈ warsawCircleSineCurve :=
    mem_warsawCircleSineCurve_iff.2 (.inl (mem_warsawCircleLimitSegment_iff.2 ⟨rfl, hy⟩))
  let a : warsawCircleSineCurve := ⟨(0, 1), hmem (by simp)⟩
  let b : warsawCircleSineCurve := ⟨(0, -1), hmem (by simp)⟩
  have hU : {p : warsawCircleSineCurve | 0 < p.val.snd} ∈ 𝓝 a :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (zero_lt_one' ℝ)
  obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.1 ‹_› a _ hU
  -- a connected neighbourhood of `a` has a point of the graph, so its closure contains `b`
  have hsub : warsawCircleSineGraph ⊆ warsawCircleSineCurve :=
    closure_warsawCircleSineGraph ▸ subset_closure
  have hd : DenseRange (inclusion hsub) :=
    (denseRange_inclusion_iff hsub).2 closure_warsawCircleSineGraph.ge
  obtain ⟨_, ⟨p, rfl⟩, hpV⟩ := hd.inter_nhds_nonempty hV
  have hp₀ : (inclusion hsub p).val.fst ≠ 0 :=
    (mem_warsawCircleSineGraph_iff.1 p.property).left.left.ne'
  have hb : b ∈ closure V := mem_of_fst_eq isClosed_closure hVc.closure (subset_closure hpV) hp₀
    (subset_closure (mem_of_mem_nhds hV)) (rfl : b.val.fst = a.val.fst)
  have hb₀ : 0 ≤ b.val.snd :=
    closure_lt_subset_le continuous_const (by fun_prop) (closure_mono hVU hb)
  norm_num [b] at hb₀

/-- The closed sine curve is compact, connected and metrizable, the intersection of any two closed
preconnected subsets is preconnected and any two arcs with the same ends are equal, but it is not a
dendrite. So local connectedness cannot be dropped in
`TauCeti.dendriteSpace_iff_forall_isClosed_isPreconnected_inter` and
`TauCeti.dendriteSpace_iff_forall_isArcBetween_eq`. -/
example : CompactSpace warsawCircleSineCurve ∧ ConnectedSpace warsawCircleSineCurve ∧
    TopologicalSpace.MetrizableSpace warsawCircleSineCurve ∧
    (∀ ⦃s t : Set warsawCircleSineCurve⦄, IsClosed s → IsClosed t → IsPreconnected s →
      IsPreconnected t → IsPreconnected (s ∩ t)) ∧
    (∀ ⦃x y : warsawCircleSineCurve⦄ ⦃s t : Set warsawCircleSineCurve⦄, IsArcBetween x y s →
      IsArcBetween x y t → s = t) ∧
    ¬ DendriteSpace warsawCircleSineCurve := by
  refine ⟨compactSpace, isConnected_iff_connectedSpace.1 ?_, inferInstance,
    fun _ _ ↦ isPreconnected_inter,
    forall_not_isJordanCurve_iff_forall_isArcBetween_eq.1 not_isJordanCurve,
    fun _ ↦ not_locallyConnectedSpace inferInstance⟩
  have h : warsawCircleSineGraph = (fun x ↦ (x, Real.sin x⁻¹)) '' Ioc 0 1 := by
    ext r
    simp [Prod.ext_iff, eq_comm]
  rw [← closure_warsawCircleSineGraph, h]
  exact ((isConnected_Ioc zero_lt_one).image _ (continuousOn_id.prodMk
    (Real.continuous_sin.comp_continuousOn
      (continuousOn_id.inv₀ fun x hx ↦ hx.left.ne')))).closure

end TauCeti.Examples.SineCurve
