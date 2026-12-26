/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast

/-!
# Domains of dependence in a larger domain

Let `D'` be a relatively open subset of the half-space `[t₀, ∞) × E` and let `p ∈ D'` depend on a
subset `S` of the initial slice, for a sound-cone field on `D'`. Followed into the past, a causal
curve ending at `p` cannot leave `D'` before it reaches the initial slice: after its last time
outside `D'` it would be a past-inextendible causal curve in `D'` which misses the initial slice.
Hence the causal past of `p` in any larger domain is contained in `D'`, and `p` still depends on
`S` there.

This is what makes developments of initial data ordered by extension behave well: enlarging a
development creates no new causal curves into the past of its points.

## Main results

* `TauCeti.CompressibleEuler.IsPastCausalCurve.mem_of_mem_futureDomainOfDependence`: the
  first-exit argument for a single curve.
* `TauCeti.CompressibleEuler.causalPast_subset_of_mem_futureDomainOfDependence`: the causal
  past of `p` in a larger domain is contained in `D'`.
* `TauCeti.CompressibleEuler.causalPast_eq_of_mem_futureDomainOfDependence`: the causal past of `p`
  is the same in `D'` and in a larger domain.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_mono`: domains of dependence grow with the
  domain and with the data.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D D' S S' : Set (ℝ × E)} {p : ℝ × E} {t₀ : ℝ}

/-- **First exit.** Let `D'` be a half-space domain and let `p` depend in `D'` on a subset of the
initial slice. A past causal curve on `[a, p.1]` ending at `p`, in a subset `D` of the half-space
which need not be contained in `D'`, stays in `D'`. -/
theorem IsPastCausalCurve.mem_of_mem_futureDomainOfDependence {a : ℝ} {x : ℝ → E}
    (hx : IsPastCausalCurve κ D p (Icc a p.1) x) (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hD' : IsHalfSpaceDomain t₀ D') (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D' S) : ∀ t ∈ Icc a p.1, (t, x t) ∈ D' := by
  by_contra! ⟨t, ht, htD'⟩
  have hxc : ContinuousOn x (Icc a p.1) := hx.locallyLipschitzOn.continuousOn
  -- Let `b` be the last time at which the curve is outside `D'`.
  obtain ⟨W, hW, hDW⟩ := isHalfSpaceDomain_def.1 hD'
  have hmem {s : ℝ} (hs : s ∈ Icc a p.1) : (s, x s) ∈ D' ↔ (s, x s) ∈ W := by
    rw [hDW]
    exact and_iff_left (hD (hx.mem s hs))
  obtain ⟨b, ⟨hb, hbW⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    ((continuousOn_id.prodMk hxc).preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl)
    inter_subset_left).exists_isGreatest ⟨t, ht, fun h ↦ htD' ((hmem ht).2 h)⟩
  have hbD' : (b, x b) ∉ D' := fun h ↦ hbW ((hmem hb).1 h)
  have hbp : b < p.1 := hb.2.lt_of_ne fun h ↦ hbD' <| by
    simpa only [h, hx.apply_fst] using futureDomainOfDependence_subset hp
  have hsub : Ioc b p.1 ⊆ Icc a p.1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hb.1)
  -- After `b` it is a past-inextendible causal curve in `D'`, so it reaches the time `t₀ ≤ b`.
  have hy : IsPastCausalCurve κ D' p (Ioc b p.1) x :=
    ⟨hx.toIsCausalCurve.restrict ordConnected_Ioc hsub
      (fun s hs ↦ (hmem (hsub hs)).2 <| by_contra fun h ↦ (hmax ⟨hsub hs, h⟩).not_gt hs.1)
      fun _ _ ↦ rfl, ⟨⟨hbp, le_rfl⟩, fun _ hs ↦ hs.2⟩, hx.apply_fst⟩
  have hinext := hy.isPastInextendible_of_notMem ((hxc b hb).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioc_mem_nhdsGT hbp) hsub)) hbD'
  have ht₀ : t₀ ∈ Ioc b p.1 := by
    rw [(hinext.eq_Icc_and_mem_of_mem_futureDomainOfDependence hy hD'.subset hS hp).1]
    exact ⟨le_rfl, hD'.le_fst (futureDomainOfDependence_subset hp)⟩
  exact ht₀.1.not_ge (hD (hx.mem b hb)).1

/-- **Causal pasts stay in a domain of dependence.** Let `D'` be a half-space domain, and let `p`
depend in `D'` on a subset of the initial slice. Then the causal past of `p` in any subset `D` of
the half-space, for example in a larger domain, is contained in `D'`: a causal curve cannot leave
`D'` into the past before it reaches the initial slice. -/
theorem causalPast_subset_of_mem_futureDomainOfDependence (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hD' : IsHalfSpaceDomain t₀ D') (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D' S) : causalPast κ D p ⊆ D' := by
  intro q hq
  obtain ⟨x, hx, hxq⟩ := mem_causalPast_iff_Icc.1 hq
  simpa only [hxq] using
    hx.mem_of_mem_futureDomainOfDependence hD hD' hS hp q.1 ⟨le_rfl, hx.isGreatest.1.1⟩

/-- If `p` depends in a half-space domain `D'` on a subset of the initial slice, then its causal
past in a larger subset of the half-space is its causal past in `D'`. -/
theorem causalPast_eq_of_mem_futureDomainOfDependence (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hD' : IsHalfSpaceDomain t₀ D') (hsub : D' ⊆ D) (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D' S) : causalPast κ D p = causalPast κ D' p :=
  (causalPast_eq_of_subset hsub
    (causalPast_subset_of_mem_futureDomainOfDependence hD hD' hS hp)).symm

/-- **Domains of dependence are monotone.** Let `D'` be a half-space domain contained in a subset
`D` of the half-space. A point which depends in `D'` on a subset `S` of the initial slice depends in
`D` on every set containing `S`. -/
theorem futureDomainOfDependence_mono (hD : D ⊆ Ici t₀ ×ˢ univ) (hD' : IsHalfSpaceDomain t₀ D')
    (hsub : D' ⊆ D) (hS : S ⊆ {t₀} ×ˢ univ) (hSS' : S ⊆ S') :
    futureDomainOfDependence κ D' S ⊆ futureDomainOfDependence κ D S' := by
  intro p hp
  have hpast := causalPast_subset_of_mem_futureDomainOfDependence hD hD' hS hp
  refine mem_futureDomainOfDependence.2
    ⟨hsub (futureDomainOfDependence_subset hp), fun J x hx hinext ↦ ?_⟩
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J x
    ⟨hx.toIsCausalCurve.of_mem fun t ht ↦ hpast (hx.mem_causalPast ht), hx.isGreatest,
      hx.apply_fst⟩
    (isPastInextendible_iff.2 fun J' y hy ↦
      isPastInextendible_iff.1 hinext J' y (hy.mono hsub (eqOn_refl _ _)))
  exact ⟨t, ht, hSS' htS⟩

end TauCeti.CompressibleEuler
