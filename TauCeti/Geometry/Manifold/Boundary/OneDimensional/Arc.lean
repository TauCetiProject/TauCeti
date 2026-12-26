/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional.Basic
public import TauCeti.Geometry.Manifold.Instances.HalfLine

/-!
# Arc coordinates, homeomorphisms and reflection

This file continues the public `IsArcIn` API of `OneDimensional.Basic`:

* `TauCeti.IsArcIn.sInf_sSup`: an arc holds exactly between the infimum and the supremum of its
  coordinates.
* `TauCeti.IsArcIn.coord_image_eq_Ioo`: the coordinates of an arc with strictly positive chart
  coordinates form an open interval.
* `TauCeti.IsArcIn.lt_of_range_eq_Ioo`, `TauCeti.IsArcIn.closure_eq_source_inter_preimage_Icc` and
  `TauCeti.IsArcIn.homeomorphIccOfRange`: the coordinate range `Ioo a b` of an arc is nondegenerate
  (`a < b`), the closure of an arc whose closure adds only its two endpoints at coordinates `a`
  and `b` is the part of the chart domain whose coordinates lie in `[a, b]`, and it is homeomorphic
  to `[a, b]` through its chart coordinate.
* `TauCeti.IsArcIn.homeomorphUnitIntervalOfRange`: the same closed arc is homeomorphic to the
  unit interval with its endpoints at `0` and `1`, together with value and endpoint lemmas.
* `TauCeti.IsArcIn.coord_reflect`: the coordinate of a chart arc reflected by
  `TauCeti.EuclideanHalfSpace.reflectChart`.
* `TauCeti.IsArcIn.reflect`: reflecting a chart arc with coordinates in `[α, β]` gives a chart arc
  with coordinates in `[C - β, C - α]`.
* `TauCeti.IsArcIn.reflect_coord_image`: the coordinate image of a reflected chart arc.
-/

public section

open Set Topology

open TauCeti.EuclideanHalfSpace

namespace TauCeti

noncomputable section

/-- An `IsArcIn` holds exactly between the infimum and the supremum of its coordinates. -/
theorem IsArcIn.sInf_sSup {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) :
    IsArcIn e (sInf ((fun z => (e z).val 0) '' K))
      (sSup ((fun z => (e z).val 0) '' K)) K where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  nonempty := h.nonempty
  target := by
    set W := (fun z => (e z).val 0) '' K
    have hne : W.Nonempty := h.nonempty.image _
    have hαs : α ≤ sInf W :=
      le_csInf hne (by rintro _ ⟨z, hz, rfl⟩; exact (h.image_subset_Icc ⟨z, hz, rfl⟩).1)
    have hsβ : sSup W ≤ β :=
      csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact (h.image_subset_Icc ⟨z, hz, rfl⟩).2)
    intro s hs
    exact h.target s ⟨hαs.trans hs.1, hs.2.trans hsβ⟩
  mem := by
    intro z hz
    refine ⟨(h.mem z hz).1, ?_⟩
    exact ⟨csInf_le h.bddBelow ⟨z, hz, rfl⟩, le_csSup h.bddAbove ⟨z, hz, rfl⟩⟩

/-- The coordinates of an arc with strictly positive chart coordinates form an open interval. -/
theorem IsArcIn.coord_image_eq_Ioo {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) (hpos : ∀ z ∈ K, 0 < (e z).val 0) :
    (fun z => (e z).val 0) '' K = Ioo (sInf ((fun z => (e z).val 0) '' K))
      (sSup ((fun z => (e z).val 0) '' K)) := by
  set W : Set ℝ := (fun z => (e z).val 0) '' K
  refine Set.Subset.antisymm ?_ (h.isConnected_image.Ioo_csInf_csSup_subset h.bddBelow h.bddAbove)
  rintro _ ⟨z, hz, rfl⟩
  have hlt : sInf W < (e z).val 0 := by
    refine lt_of_le_of_ne (csInf_le h.bddBelow ⟨z, hz, rfl⟩) fun heq => ?_
    exact (hpos z hz).ne' (heq ▸ h.sInf_eq_zero_of_mem (by rw [heq]; exact ⟨z, hz, rfl⟩))
  have hgt : (e z).val 0 < sSup W := by
    refine lt_of_le_of_ne (le_csSup h.bddAbove ⟨z, hz, rfl⟩) fun heq => ?_
    exact h.sSup_notMem (by rw [← heq]; exact ⟨z, hz, rfl⟩)
  exact ⟨hlt, hgt⟩

/-- An arc with coordinate range `Ioo a b` has `a < b`. -/
theorem IsArcIn.lt_of_range_eq_Ioo {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M}
    (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b) :
    a < b := by
  obtain ⟨z, hz⟩ := h.nonempty
  have hz' : (e z).val 0 ∈ Ioo a b := by
    rw [← himg]
    exact ⟨⟨z, hz⟩, rfl⟩
  exact hz'.1.trans hz'.2

/-- A chart arc whose closure is contained in the arc together with its two endpoints `p` and `q`
at coordinates `a` and `b` has, on its closure, exactly the coordinates in `[a, b]`. -/
theorem IsArcIn.closure_eq_source_inter_preimage_Icc {M : Type*} [TopologicalSpace M] [T2Space M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M} {p q : M}
    (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b)
    (hp_mem : p ∈ closure K) (hq_mem : q ∈ closure K)
    (hp_coord : (e p).val 0 = a) (hq_coord : (e q).val 0 = b)
    (hclosure_subset : closure K ⊆ K ∪ {p, q}) :
    closure K = e.source ∩ (fun z => (e z).val 0) ⁻¹' Icc a b := by
  have hab : a < b := h.lt_of_range_eq_Ioo himg
  have hsrc : ∀ {z : M}, z ∈ closure K → z ∈ e.source := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact (h.mem z hzK).1
    · exact (h.coord_of_mem_closure hz hzK).1
  have hp_src : p ∈ e.source := hsrc hp_mem
  have hq_src : q ∈ e.source := hsrc hq_mem
  ext z
  constructor
  · intro hz
    refine ⟨hsrc hz, ?_⟩
    rw [Set.mem_preimage]
    by_cases hzK : z ∈ K
    · have hzI : (e z).val 0 ∈ Ioo a b := by
        rw [← himg]
        exact ⟨⟨z, hzK⟩, rfl⟩
      exact ⟨hzI.1.le, hzI.2.le⟩
    · rcases hclosure_subset hz with h' | h'
      · exact (hzK h').elim
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
        rcases h' with rfl | rfl
        · rw [hp_coord]
          exact ⟨le_rfl, hab.le⟩
        · rw [hq_coord]
          exact ⟨hab.le, le_rfl⟩
  · rintro ⟨hzsrc, hzIcc⟩
    rw [Set.mem_preimage] at hzIcc
    rcases lt_or_eq_of_le hzIcc.1 with hlt | hlt
    · rcases lt_or_eq_of_le hzIcc.2 with hgt | hgt
      · have hmem : (e z).val 0 ∈ Set.range (fun w : K => (e w).val 0) := by
          rw [himg]
          exact ⟨hlt, hgt⟩
        obtain ⟨w, hw⟩ := hmem
        have hzw : w.val = z := injOn_coord (h.mem w.val w.property).1 hzsrc hw
        exact subset_closure (hzw ▸ w.property)
      · have hzq : z = q := injOn_coord hzsrc hq_src (hgt.trans hq_coord.symm)
        rw [hzq]
        exact hq_mem
    · have hzp : z = p := injOn_coord hzsrc hp_src (hlt.symm.trans hp_coord.symm)
      rw [hzp]
      exact hp_mem

/-- **Closed-arc parametrization, with explicit endpoints.** A chart arc whose coordinate range is
`Ioo a b` and whose closure adds only its two endpoints `p` and `q` at coordinates `a` and `b` is
homeomorphic on its closure to `[a, b]` through its chart coordinate. -/
noncomputable def IsArcIn.homeomorphIccOfRange {M : Type*} [TopologicalSpace M] [T2Space M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M} {p q : M}
    (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b)
    (hp_mem : p ∈ closure K) (hq_mem : q ∈ closure K)
    (hp_coord : (e p).val 0 = a) (hq_coord : (e q).val 0 = b)
    (hclosure_subset : closure K ⊆ K ∪ {p, q}) :
    closure K ≃ₜ Icc a b := by
  have hcl :=
    h.closure_eq_source_inter_preimage_Icc himg hp_mem hq_mem hp_coord hq_coord hclosure_subset
  have hab : a < b := h.lt_of_range_eq_Ioo himg
  have ha : 0 ≤ a := by
    have hne : (Set.range (fun z : K => (e z).val 0)).Nonempty := by
      rw [← Set.image_eq_range (fun z : M => (e z).val 0) K]
      exact h.nonempty.image _
    have hle : 0 ≤ sInf (Set.range (fun z : K => (e z).val 0)) :=
      le_csInf hne (by rintro _ ⟨z, rfl⟩; exact (e z).property)
    rwa [himg, csInf_Ioo hab] at hle
  have hc : IsEmbedding (fun w : EuclideanHalfSpace 1 => w.val 0) :=
    Function.LeftInverse.isEmbedding normalRay_normalCoord continuous_normalRay (by fun_prop)
  have hcont : (fun w : EuclideanHalfSpace 1 => w.val 0) '' (e '' closure K) = Icc a b := by
    ext s
    constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      exact (hcl ▸ hz).2
    · intro hs
      have hst : normalRay s ∈ e.target := h.target s hs
      have hzsrc : e.symm (normalRay s) ∈ e.source := e.map_target hst
      have hcoord : (e (e.symm (normalRay s))).val 0 = s := by
        rw [e.right_inv hst, normalRay_coe_apply_of_nonneg (ha.trans hs.1)]
      have hz : e.symm (normalRay s) ∈ closure K := by
        rw [hcl]
        refine ⟨hzsrc, ?_⟩
        rw [Set.mem_preimage]
        rw [hcoord]
        exact hs
      exact ⟨e (e.symm (normalRay s)), ⟨e.symm (normalRay s), hz, rfl⟩, hcoord⟩
  exact (e.homeomorphOfImageSubsetSource (fun z hz => (hcl ▸ hz).1) rfl).trans
    ((hc.homeomorphImage (e '' closure K)).trans (Homeomorph.setCongr hcont))

@[simp]
theorem IsArcIn.homeomorphIccOfRange_apply {M : Type*} [TopologicalSpace M] [T2Space M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M} {p q : M}
    (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b)
    (hp_mem : p ∈ closure K) (hq_mem : q ∈ closure K)
    (hp_coord : (e p).val 0 = a) (hq_coord : (e q).val 0 = b)
    (hclosure_subset : closure K ⊆ K ∪ {p, q}) (z : closure K) :
    (h.homeomorphIccOfRange himg hp_mem hq_mem hp_coord hq_coord hclosure_subset z).val =
      (e z).val 0 := (rfl)

/-- **Unit-interval arc parametrization, with explicit endpoints.** A chart arc whose coordinate
range is `Ioo a b` and whose closure adds only its two endpoints `p` and `q` at coordinates `a`
and `b` is homeomorphic on its closure to the unit interval, with `p` at `0` and `q` at `1`. -/
noncomputable def IsArcIn.homeomorphUnitIntervalOfRange {M : Type*} [TopologicalSpace M]
    [T2Space M] {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M}
    {p q : M} (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b)
    (hp_mem : p ∈ closure K) (hq_mem : q ∈ closure K)
    (hp_coord : (e p).val 0 = a) (hq_coord : (e q).val 0 = b)
    (hclosure_subset : closure K ⊆ K ∪ {p, q}) :
    closure K ≃ₜ unitInterval :=
  (h.homeomorphIccOfRange himg hp_mem hq_mem hp_coord hq_coord hclosure_subset).trans
    (iccHomeoI a b (h.lt_of_range_eq_Ioo himg))

@[simp]
theorem IsArcIn.homeomorphUnitIntervalOfRange_apply {M : Type*} [TopologicalSpace M] [T2Space M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M} {p q : M}
    (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b)
    (hp_mem : p ∈ closure K) (hq_mem : q ∈ closure K)
    (hp_coord : (e p).val 0 = a) (hq_coord : (e q).val 0 = b)
    (hclosure_subset : closure K ⊆ K ∪ {p, q}) (z : closure K) :
    (h.homeomorphUnitIntervalOfRange himg hp_mem hq_mem hp_coord hq_coord hclosure_subset
      z).val = ((e z).val 0 - a) / (b - a) := by
  unfold IsArcIn.homeomorphUnitIntervalOfRange
  rw [Homeomorph.trans_apply, iccHomeoI_apply_coe, IsArcIn.homeomorphIccOfRange_apply]

@[simp]
theorem IsArcIn.homeomorphUnitIntervalOfRange_symm_zero {M : Type*} [TopologicalSpace M]
    [T2Space M] {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M}
    {p q : M} (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b)
    (hp_mem : p ∈ closure K) (hq_mem : q ∈ closure K)
    (hp_coord : (e p).val 0 = a) (hq_coord : (e q).val 0 = b)
    (hclosure_subset : closure K ⊆ K ∪ {p, q}) :
    ((h.homeomorphUnitIntervalOfRange himg hp_mem hq_mem hp_coord hq_coord
      hclosure_subset).symm 0 : M) = p := by
  have hpt : h.homeomorphUnitIntervalOfRange himg hp_mem hq_mem hp_coord hq_coord
      hclosure_subset ⟨p, hp_mem⟩ = 0 := by
    apply Subtype.ext
    simp only [IsArcIn.homeomorphUnitIntervalOfRange_apply, hp_coord]
    simp
  rw [← hpt, Homeomorph.symm_apply_apply]

@[simp]
theorem IsArcIn.homeomorphUnitIntervalOfRange_symm_one {M : Type*} [TopologicalSpace M]
    [T2Space M] {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {a b : ℝ} {K : Set M}
    {p q : M} (h : IsArcIn e a b K) (himg : Set.range (fun z : K => (e z).val 0) = Ioo a b)
    (hp_mem : p ∈ closure K) (hq_mem : q ∈ closure K)
    (hp_coord : (e p).val 0 = a) (hq_coord : (e q).val 0 = b)
    (hclosure_subset : closure K ⊆ K ∪ {p, q}) :
    ((h.homeomorphUnitIntervalOfRange himg hp_mem hq_mem hp_coord hq_coord
      hclosure_subset).symm 1 : M) = q := by
  have hab : a < b := h.lt_of_range_eq_Ioo himg
  have hpt : h.homeomorphUnitIntervalOfRange himg hp_mem hq_mem hp_coord hq_coord
      hclosure_subset ⟨q, hq_mem⟩ = 1 := by
    apply Subtype.ext
    simp only [IsArcIn.homeomorphUnitIntervalOfRange_apply, hq_coord]
    exact div_self (sub_ne_zero.mpr hab.ne')
  rw [← hpt, Homeomorph.symm_apply_apply]

/-- The coordinate in the chart obtained by composing `e` with `reflectChart C`. -/
lemma IsArcIn.coord_reflect {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) {C : ℝ} (hβC : β < C) {z : M} (hz : z ∈ K) :
    ((e.trans (reflectChart C)) z).val 0 = C - (e z).val 0 := by
  rw [OpenPartialHomeomorph.trans_apply]
  exact reflectChart_coord (by linarith [(h.mem z hz).2.2])

/-- Composing a chart arc with the reflection `reflectChart C` turns an arc with coordinates in
`[α, β]` into an arc with coordinates in `[C - β, C - α]`. -/
theorem IsArcIn.reflect {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K) (hα : 0 < α) {C : ℝ} (hβC : β < C) :
    IsArcIn (e.trans (reflectChart C)) (C - β) (C - α) K where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  nonempty := h.nonempty
  target := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1, hβC]
    rw [OpenPartialHomeomorph.trans_target]
    constructor
    · rw [reflectChart_target, Set.mem_ofPred_eq, normalRay_coe_apply_of_nonneg hs0]
      exact ⟨by linarith [hs.1, hβC], by linarith [hs.2, hα]⟩
    · rw [Set.mem_preimage, reflectChart_symm, reflectChart_apply_normalRay C s hs0]
      apply h.target
      constructor <;> linarith [hs.1, hs.2]
  mem := by
    intro z hz
    have hz' := h.mem z hz
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hz'.1, ?_⟩, ?_⟩
    · rw [reflectChart_source, Set.mem_ofPred_eq]
      exact ⟨by linarith [hz'.2.1, hα], by linarith [hz'.2.2, hβC]⟩
    · rw [h.coord_reflect hβC hz]
      exact ⟨by linarith [hz'.2.1, hz'.2.2], by linarith [hz'.2.1, hz'.2.2]⟩

/-- The coordinate image of a reflected chart arc is the reflected interval. -/
lemma IsArcIn.reflect_coord_image {M : Type*} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 1)} {α β : ℝ} {K : Set M}
    (h : IsArcIn e α β K)
    (himg : (fun z => (e z).val 0) '' K = Ioo α β) {C : ℝ} (hβC : β < C) :
    (fun z => ((e.trans (reflectChart C)) z).val 0) '' K = Ioo (C - β) (C - α) := by
  have h1 : (fun z => ((e.trans (reflectChart C)) z).val 0) '' K =
      (fun z => C - (e z).val 0) '' K := by
    refine Set.image_congr fun z hz => ?_
    exact h.coord_reflect hβC hz
  rw [h1, ← Set.image_image, himg, Set.image_const_sub_Ioo]

end

end TauCeti

end
