/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import TauCeti.Analysis.PDE.HalfSpaceDomain
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast

/-!
# Domains of dependence in a larger domain

Let `D'` be a relatively open subset of the half-space `[t₀, ∞) × E` and let `p ∈ D'`. Follow a
causal curve ending at `p` into the past, in a set which need not be contained in `D'`. If it is
outside `D'` at some time `t ≥ t₀`, then after its last time outside `D'` it is a past-inextendible
causal curve in `D'`. So if `p` depends in `D'` on a set `S`, the curve has met `S` before it left
`D'`. Hence `p` still depends on `S` in any larger domain. If moreover `S` lies in the initial
slice, the causal past of `p` in a larger subset of the half-space is contained in `D'`.

This is what makes developments of initial data ordered by extension behave well: enlarging a
development creates no new causal curves into the past of its points.

## Main results

* `TauCeti.CompressibleEuler.IsPastCausalCurve.exists_isPastInextendible_Ioc_of_notMem`: a causal
  curve which is outside `D'` at some time `t ≥ t₀` is past-inextendible in `D'` after its last time
  outside `D'`.
* `TauCeti.CompressibleEuler.causalPast_subset_of_mem_futureDomainOfDependence`: the causal
  past of `p` in a larger subset of the half-space is contained in `D'`.
* `TauCeti.CompressibleEuler.causalPast_eq_of_mem_futureDomainOfDependence`: the causal past of `p`
  is the same in `D'` and in a larger subset of the half-space.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_mono`: domains of dependence grow with the
  domain and with the data.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D D' S S' : Set (ℝ × E)} {p : ℝ × E} {t₀ : ℝ}
  {J : Set ℝ} {x : ℝ → E}

/-- **First exit.** Let `D'` be a half-space domain containing `p`. If a past causal curve ending at
`p`, in some set `D`, is outside `D'` at a time `t ≥ t₀`, then after its last time `b` outside `D'`
it is a past-inextendible causal curve in `D'`. -/
theorem IsPastCausalCurve.exists_isPastInextendible_Ioc_of_notMem
    (hx : IsPastCausalCurve κ D p J x) (hD' : IsHalfSpaceDomain t₀ D') (hp : p ∈ D') {t : ℝ}
    (ht : t ∈ J) (ht₀ : t₀ ≤ t) (htD' : (t, x t) ∉ D') :
    ∃ b ∈ Ico t p.1, (b, x b) ∉ D' ∧ IsPastCausalCurve κ D' p (Ioc b p.1) x ∧
      IsPastInextendible κ D' p (Ioc b p.1) x := by
  have htJ : Icc t p.1 ⊆ J := hx.ordConnected.out ht hx.isGreatest.1
  have hxc : ContinuousOn x (Icc t p.1) := hx.locallyLipschitzOn.continuousOn.mono htJ
  obtain ⟨W, hW, hDW⟩ := isHalfSpaceDomain_def.1 hD'
  have hmem {s : ℝ} (hs : s ∈ Icc t p.1) : (s, x s) ∈ D' ↔ (s, x s) ∈ W := by
    rw [hDW]
    exact and_iff_left ⟨ht₀.trans hs.1, mem_univ _⟩
  -- The times outside `D'` form a compact set; let `b` be the last one.
  obtain ⟨b, ⟨hb, hbW⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    ((continuousOn_id.prodMk hxc).preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl)
    inter_subset_left).exists_isGreatest
    ⟨t, ⟨le_rfl, hx.isGreatest.2 ht⟩, fun h ↦ htD' ((hmem ⟨le_rfl, hx.isGreatest.2 ht⟩).2 h)⟩
  have hbD' : (b, x b) ∉ D' := fun h ↦ hbW ((hmem hb).1 h)
  have hbp : b < p.1 := hb.2.lt_of_ne fun h ↦ hbD' <| by simpa only [h, hx.apply_fst] using hp
  have hsub : Ioc b p.1 ⊆ Icc t p.1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hb.1)
  have hy : IsPastCausalCurve κ D' p (Ioc b p.1) x :=
    hx.restrict ordConnected_Ioc (hsub.trans htJ) ⟨hbp, le_rfl⟩
      (fun s hs ↦ (hmem (hsub hs)).2 <| by_contra fun h ↦ (hmax ⟨hsub hs, h⟩).not_gt hs.1)
      fun _ _ ↦ rfl
  exact ⟨b, ⟨hb.1, hbp⟩, hbD', hy, hy.isPastInextendible_of_notMem
    ((hxc b hb).mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsGT hbp) hsub)) hbD'⟩

/-- Let `D'` be a half-space domain and let `p` depend in `D'` on a subset of the initial slice. A
past causal curve ending at `p`, in a set `D` which need not be contained in `D'`, stays in `D'` as
long as its times are at least `t₀`. -/
theorem IsPastCausalCurve.mem_of_mem_futureDomainOfDependence
    (hx : IsPastCausalCurve κ D p J x) (hD' : IsHalfSpaceDomain t₀ D') (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D' S) {t : ℝ} (ht : t ∈ J) (ht₀ : t₀ ≤ t) :
    (t, x t) ∈ D' := by
  by_contra htD'
  obtain ⟨b, hb, -, hy, hinext⟩ := hx.exists_isPastInextendible_Ioc_of_notMem hD'
    (futureDomainOfDependence_subset hp) ht ht₀ htD'
  obtain ⟨s, hs, hsS⟩ := (mem_futureDomainOfDependence.1 hp).2 _ x hy hinext
  obtain rfl : s = t₀ := (hS hsS).1
  exact (ht₀.trans hb.1).not_gt hs.1

/-- **Causal pasts stay in a domain of dependence.** Let `D'` be a half-space domain, and let `p`
depend in `D'` on a subset of the initial slice. Then the causal past of `p` in any subset `D` of
the half-space, for example in a larger domain, is contained in `D'`: a causal curve cannot leave
`D'` into the past before it reaches the initial slice. -/
theorem causalPast_subset_of_mem_futureDomainOfDependence (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hD' : IsHalfSpaceDomain t₀ D') (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D' S) : causalPast κ D p ⊆ D' := by
  intro q hq
  obtain ⟨x, hx, hxq⟩ := mem_causalPast_iff_Icc.1 hq
  simpa only [hxq] using hx.mem_of_mem_futureDomainOfDependence hD' hS hp
    ⟨le_rfl, hx.isGreatest.1.1⟩ (hD (causalPast_subset hq)).1

/-- If `p` depends in a half-space domain `D'` on a subset of the initial slice, then its causal
past in a larger subset of the half-space is its causal past in `D'`. -/
theorem causalPast_eq_of_mem_futureDomainOfDependence (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hD' : IsHalfSpaceDomain t₀ D') (hsub : D' ⊆ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D' S) : causalPast κ D p = causalPast κ D' p :=
  (causalPast_eq_of_subset hsub
    (causalPast_subset_of_mem_futureDomainOfDependence hD hD' hS hp)).symm

/-- **Domains of dependence are monotone.** Let `D'` be a half-space domain contained in `D`. A
point which depends in `D'` on a set `S` depends in `D` on every set containing `S`. -/
theorem futureDomainOfDependence_mono (hD' : IsHalfSpaceDomain t₀ D') (hsub : D' ⊆ D)
    (hSS' : S ⊆ S') : futureDomainOfDependence κ D' S ⊆ futureDomainOfDependence κ D S' := by
  intro p hp
  have hpD' := futureDomainOfDependence_subset hp
  refine mem_futureDomainOfDependence.2 ⟨hsub hpD', fun J x hx hinext ↦ ?_⟩
  -- It suffices that a part of the curve is a past-inextendible causal curve in `D'`.
  suffices h : ∃ K ⊆ J, IsPastCausalCurve κ D' p K x ∧ IsPastInextendible κ D' p K x by
    obtain ⟨K, hKJ, hK, hKinext⟩ := h
    obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 K x hK hKinext
    exact ⟨t, hKJ ht, hSS' htS⟩
  by_cases! h : ∃ t ∈ J, t₀ ≤ t ∧ (t, x t) ∉ D'
  · obtain ⟨t, ht, ht₀, htD'⟩ := h
    obtain ⟨b, hb, -, hy, hyinext⟩ :=
      hx.exists_isPastInextendible_Ioc_of_notMem hD' hpD' ht ht₀ htD'
    exact ⟨_, Ioc_subset_Icc_self.trans ((Icc_subset_Icc_left hb.1).trans
      (hx.ordConnected.out ht hx.isGreatest.1)), hy, hyinext⟩
  -- Otherwise the part at times `t ≥ t₀` is in `D'`. It is inextendible in `D ∩ [t₀, ∞) × E`.
  have hcut := hinext.inter_Ici hx rfl (eqOn_refl κ _) (hD'.le_fst hpD')
  exact ⟨J ∩ Ici t₀, inter_subset_left,
    hx.restrict (hx.ordConnected.inter ordConnected_Ici) inter_subset_left
      ⟨hx.isGreatest.1, hD'.le_fst hpD'⟩ (fun t ht ↦ h t ht.1 ht.2) fun _ _ ↦ rfl,
    isPastInextendible_iff.2 fun J' y hy ↦ isPastInextendible_iff.1 hcut J' y
      (hy.mono (subset_inter hsub hD'.subset) (eqOn_refl _ _))⟩

end TauCeti.CompressibleEuler
