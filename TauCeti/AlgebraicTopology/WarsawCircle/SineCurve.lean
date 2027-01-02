/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.WarsawCircle.Basic
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.JordanCurve.Separation

/-!
# Connected subsets of the closed topologist's sine curve

The closed topologist's sine curve `TauCeti.warsawCircleSineCurve` is the closure of the graph of
`sin x⁻¹` for `0 < x ≤ 1`. This file shows that the intersection of any two closed preconnected
subsets of it is preconnected, that it contains no Jordan curve, and that it is not locally
connected.

The reason is that a closed connected subset with a point off the limit segment `{0} × [-1, 1]` is
the preimage of an interval under the projection to the first coordinate: if it contains one point
of the limit segment, it contains the whole segment.

## Main results

* `IsClosed.isPreconnected_inter_of_warsawCircleSineCurve`: in the closed sine curve, the
  intersection of two closed preconnected sets is preconnected.
* `Set.not_isJordanCurve_of_warsawCircleSineCurve`: the closed sine curve contains no Jordan curve.
* `TauCeti.not_locallyConnectedSpace_warsawCircleSineCurve`: it is not locally connected.

## References

* D. Bolla and D. Loeffler, `Counterexamples.TopologistsSineCurve` in the Mathlib repository, for
  the oscillation argument: near the limit segment the graph takes every height in `[-1, 1]`, and a
  connected set that reaches the segment passes through these points by the intermediate value
  theorem. The first part is `TauCeti.exists_mem_Ioc_warsawCircleSineGraph`, used here through
  `TauCeti.closure_warsawCircleSineGraph`.
-/

public section

open Set Topology

namespace TauCeti

variable {p q : warsawCircleSineCurve} {s t : Set warsawCircleSineCurve}

/-- The projection of the closed sine curve to the first coordinate is continuous. -/
private theorem continuous_fst_val :
    Continuous fun p : warsawCircleSineCurve ↦ p.val.fst := by fun_prop

/-- A point of the closed sine curve off the limit segment is determined by its first
coordinate. -/
private theorem eq_of_fst_eq (hp : p.val.fst ≠ 0) (h : p.val.fst = q.val.fst) : p = q :=
  Subtype.ext <| injOn_fst_warsawCircleSineGraph
    (mem_warsawCircleSineGraph_of_mem_warsawCircleSineCurve p.property hp)
    (mem_warsawCircleSineGraph_of_mem_warsawCircleSineCurve q.property (h ▸ hp)) h

/-- A closed preconnected subset of the closed sine curve that has a point `p` off the limit segment
is a union of fibres of the projection to the first coordinate. -/
private theorem mem_of_fst_eq (hs : IsClosed s) (hsc : IsPreconnected s) (hp : p ∈ s)
    (hp₀ : p.val.fst ≠ 0) {r : warsawCircleSineCurve} (hq : q ∈ s)
    (h : r.val.fst = q.val.fst) : r ∈ s := by
  obtain hr | hr := ne_or_eq r.val.fst 0
  · exact eq_of_fst_eq hr h ▸ hq
  have hpos : 0 < p.val.fst := (mem_warsawCircleSineGraph_iff.1 <|
    mem_warsawCircleSineGraph_of_mem_warsawCircleSineCurve p.property hp₀).left.left
  -- the part of the graph to the left of `p` lies in `s`, and `r` lies in its closure
  have hsub : warsawCircleSineGraph ∩ {a | a.fst < p.val.fst} ⊆ Subtype.val '' s := by
    rintro a ⟨ha, hap⟩
    have ha₀ : 0 < a.fst := (mem_warsawCircleSineGraph_iff.1 ha).left.left
    obtain ⟨u, hu, hua⟩ := hsc.intermediate_value hq hp continuous_fst_val.continuousOn
      ⟨(h.symm.trans hr).trans_le ha₀.le, (mem_ofPred.1 hap).le⟩
    refine ⟨u, hu, ?_⟩
    exact congrArg Subtype.val <| eq_of_fst_eq
      (q := ⟨a, mem_warsawCircleSineCurve_iff.2 (.inr ha)⟩) (ne_of_eq_of_ne hua ha₀.ne') hua
  have hrc : r.val ∈ closure (warsawCircleSineGraph ∩ {a | a.fst < p.val.fst}) :=
    (isOpen_lt continuous_fst continuous_const).closure_inter
      ⟨closure_warsawCircleSineGraph.ge r.property, mem_ofPred.2 (hr.trans_lt hpos)⟩
  exact Subtype.val_injective.mem_set_image.1 <| closure_minimal hsub
    (isClosed_warsawCircleSineCurve.isClosedMap_subtypeVal s hs) hrc

/-- The fibres of the projection of the closed sine curve to the first coordinate are
preconnected. -/
private theorem isPreconnected_preimage_singleton (x : ℝ) :
    IsPreconnected ((fun p : warsawCircleSineCurve ↦ p.val.fst) ⁻¹' {x}) := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [← preimage_preimage (g := Prod.fst) (f := Subtype.val),
      ← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      warsawCircleSineCurve_inter_preimage_fst_zero]
    exact isConnected_warsawCircleLimitSegment.isPreconnected
  · refine Subsingleton.isPreconnected fun p hp q hq ↦ ?_
    rw [mem_preimage, mem_singleton_iff] at hp hq
    exact eq_of_fst_eq (ne_of_eq_of_ne hp hx) (hp.trans hq.symm)

/-- A preconnected subset of the limit segment and a closed preconnected set have a preconnected
intersection. -/
private theorem isPreconnected_inter_of_fst_eq_zero (hs : IsPreconnected s) (ht : IsClosed t)
    (htc : IsPreconnected t) (hs₀ : ∀ p ∈ s, p.val.fst = 0) : IsPreconnected (s ∩ t) := by
  by_cases! ht₀ : ∀ p ∈ t, p.val.fst = 0
  · -- both sets are intervals in the limit segment, where the second coordinate is injective
    let g : warsawCircleSineCurve → ℝ := fun p ↦ p.val.snd
    have hg : Continuous g := by fun_prop
    have h : Prod.mk 0 '' (g '' s ∩ g '' t) = Subtype.val '' (s ∩ t) := by
      rw [← image_inter_on fun q hq p hp hqp ↦
        Subtype.ext (Prod.ext ((ht₀ q hq).trans (hs₀ p hp).symm) hqp), image_image]
      exact image_congr fun p hp ↦ Prod.ext (hs₀ p hp.left).symm rfl
    rw [← IsInducing.subtypeVal.isPreconnected_image, ← h]
    exact ((hs.image g hg.continuousOn).ordConnected.inter
      (htc.image g hg.continuousOn).ordConnected).isPreconnected.image _ (by fun_prop)
  · obtain ⟨q, hq, hq₀⟩ := ht₀
    obtain hst | ⟨r, hrs, hrt⟩ := (s ∩ t).eq_empty_or_nonempty
    · exact hst ▸ isPreconnected_empty
    · -- the limit segment meets `t`, so it lies in `t`
      rwa [inter_eq_left.2 fun p hp ↦
        mem_of_fst_eq ht htc hq hq₀ hrt ((hs₀ p hp).trans (hs₀ r hrs).symm)]

/-- In the closed sine curve, the intersection of two closed preconnected sets is preconnected. -/
theorem _root_.IsClosed.isPreconnected_inter_of_warsawCircleSineCurve (hs : IsClosed s)
    (ht : IsClosed t) (hsc : IsPreconnected s) (htc : IsPreconnected t) :
    IsPreconnected (s ∩ t) := by
  by_cases! hs₀ : ∀ p ∈ s, p.val.fst = 0
  · exact isPreconnected_inter_of_fst_eq_zero hsc ht htc hs₀
  by_cases! ht₀ : ∀ p ∈ t, p.val.fst = 0
  · exact inter_comm s t ▸ isPreconnected_inter_of_fst_eq_zero htc hs hsc ht₀
  obtain ⟨p, hp, hp₀⟩ := hs₀
  obtain ⟨q, hq, hq₀⟩ := ht₀
  have : CompactSpace warsawCircleSineCurve :=
    isCompact_iff_compactSpace.1 isCompact_warsawCircleSineCurve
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
theorem _root_.Set.not_isJordanCurve_of_warsawCircleSineCurve (C : Set warsawCircleSineCurve) :
    ¬ IsJordanCurve C :=
  not_isJordanCurve_of_forall_isClosed_isPreconnected_inter
    (fun _ _ ↦ IsClosed.isPreconnected_inter_of_warsawCircleSineCurve) C

/-- The closed sine curve is not locally connected. -/
theorem not_locallyConnectedSpace_warsawCircleSineCurve :
    ¬ LocallyConnectedSpace warsawCircleSineCurve := by
  intro _
  -- the limit segment contains the points `a` and `b` of height `1` and `-1`
  have hmem {y : ℝ} (hy : y ∈ Icc (-1) 1) : ((0, y) : ℝ × ℝ) ∈ warsawCircleSineCurve :=
    mem_warsawCircleSineCurve_iff.2 (.inl (mem_warsawCircleLimitSegment_iff.2 ⟨rfl, hy⟩))
  let a : warsawCircleSineCurve := ⟨(0, 1), hmem (by simp)⟩
  let b : warsawCircleSineCurve := ⟨(0, -1), hmem (by simp)⟩
  have hU : {p : warsawCircleSineCurve | 0 < p.val.snd} ∈ 𝓝 a :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (mem_ofPred.2 (zero_lt_one' ℝ))
  obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.1 ‹_› a _ hU
  -- a connected neighbourhood of `a` has a point of the graph, so its closure contains `b`
  have hsub : warsawCircleSineGraph ⊆ warsawCircleSineCurve :=
    closure_warsawCircleSineGraph ▸ subset_closure
  have hd : DenseRange (inclusion hsub) :=
    (denseRange_inclusion_iff hsub).2 closure_warsawCircleSineGraph.ge
  obtain ⟨p, hpV⟩ := hd.mem_nhds hV
  have hp₀ : (inclusion hsub p).val.fst ≠ 0 := by
    rw [coe_inclusion]
    exact (mem_warsawCircleSineGraph_iff.1 p.property).left.left.ne'
  have hb : b ∈ closure V := mem_of_fst_eq isClosed_closure hVc.closure (subset_closure hpV) hp₀
    (subset_closure (mem_of_mem_nhds hV)) (rfl : b.val.fst = a.val.fst)
  have hb₀ : b ∈ {p : warsawCircleSineCurve | 0 ≤ p.val.snd} :=
    closure_lt_subset_le continuous_const (by fun_prop) (closure_mono hVU hb)
  rw [mem_ofPred_eq] at hb₀
  norm_num [b] at hb₀

end TauCeti
