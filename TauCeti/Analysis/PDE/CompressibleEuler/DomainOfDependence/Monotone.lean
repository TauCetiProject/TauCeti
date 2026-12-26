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
curve ending at `p` cannot leave `D'` before it reaches the initial slice: up to its first exit it
is a causal curve in `D'`, and its past-inextendible extension in `D'` reaches the time `t₀`.
Hence the causal past of `p` in any larger domain is contained in `D'`, and `p` still depends on
`S` there.

This is what makes developments of initial data ordered by extension behave well: enlarging a
development creates no new causal curves into the past of its points.

## Main results

* `TauCeti.CompressibleEuler.causalPast_subset_of_mem_futureDomainOfDependence`: the first-exit
  argument.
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
private theorem IsPastCausalCurve.mem_of_mem_futureDomainOfDependence {a : ℝ} {x : ℝ → E}
    (hx : IsPastCausalCurve κ D p (Icc a p.1) x) (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hD' : IsHalfSpaceDomain t₀ D') (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D' S) : ∀ t ∈ Icc a p.1, (t, x t) ∈ D' := by
  have hap : a ≤ p.1 := hx.isGreatest.1.1
  have hxc : ContinuousOn x (Icc a p.1) := hx.locallyLipschitzOn.continuousOn
  -- The times from which on the curve stays in `D'`.
  set J : Set ℝ := {t ∈ Icc a p.1 | ∀ s ∈ Icc t p.1, (s, x s) ∈ D'}
  have hpJ : p.1 ∈ J := ⟨⟨hap, le_rfl⟩, fun s hs ↦ by
    obtain rfl : s = p.1 := le_antisymm hs.2 hs.1
    simpa only [hx.apply_fst] using futureDomainOfDependence_subset hp⟩
  have hJup {s t : ℝ} (hs : s ∈ J) (hst : s ≤ t) (ht : t ≤ p.1) : t ∈ J :=
    ⟨⟨hs.1.1.trans hst, ht⟩, fun r hr ↦ hs.2 r ⟨hst.trans hr.1, hr.2⟩⟩
  -- There the curve extends to a causal curve `y` in `D'` on `[t₀, p.1]`.
  obtain ⟨J', y, hJJ', hyx, hy, hinext⟩ := (hx.restrict (Ω := D') (κ' := κ) (K := J)
    ⟨fun s hs t ht r hr ↦ hJup hs hr.1 (hr.2.trans ht.1.2)⟩ (fun t ht ↦ ht.1) hpJ
    (fun t ht ↦ ht.2 t ⟨le_rfl, ht.1.2⟩) fun _ _ ↦ rfl).exists_isPastInextendible
  obtain ⟨rfl, -⟩ := hinext.eq_Icc_and_mem_of_mem_futureDomainOfDependence hy hD'.subset hS hp
  -- The first of these times.
  have hbelow : BddBelow J := ⟨a, fun t ht ↦ ht.1.1⟩
  set b := sInf J
  have hab : a ≤ b := le_csInf ⟨_, hpJ⟩ fun t ht ↦ ht.1.1
  have hbp : b ≤ p.1 := csInf_le hbelow hpJ
  have hbJ {t : ℝ} (ht : b < t) (htp : t ≤ p.1) : t ∈ J := by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨_, hpJ⟩ ht
    exact hJup hs hst.le htp
  have hb₀ : t₀ ≤ b := le_csInf ⟨_, hpJ⟩ fun t ht ↦ (hD (hx.mem t ht.1)).1
  -- At this time the curve is still at the point of `y`, which lies in `D'`.
  have hxy : x b = y b := by
    rcases hbp.eq_or_lt with h | h
    · rw [h, hx.apply_fst, hy.apply_fst]
    have hx' := (hxc b ⟨hab, hbp⟩).mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hab))
    have hy' := (hy.locallyLipschitzOn.continuousOn b ⟨hb₀, hbp⟩).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hb₀))
    have := left_nhdsWithin_Ioc_neBot h
    exact tendsto_nhds_unique (hx'.tendsto.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hyx (hbJ ht.1 ht.2)).symm) hy'.tendsto
  have hbD' : (b, x b) ∈ D' := hxy ▸ hy.mem b ⟨hb₀, hbp⟩
  have hbmem : b ∈ J := ⟨⟨hab, hbp⟩, fun s hs ↦ hs.1.eq_or_lt.elim (fun h ↦ h ▸ hbD')
    fun h ↦ (hbJ h hs.2).2 s ⟨le_rfl, hs.2⟩⟩
  -- If it were later than `a`, the curve would be in `D'` a little earlier.
  suffices h : b = a from fun t ht ↦ (h ▸ hbmem).2 t ht
  by_contra hne
  have hab' : a < b := lt_of_le_of_ne hab (Ne.symm hne)
  have hev : ∀ᶠ t in 𝓝[Icc a p.1] b, (t, x t) ∈ D' :=
    (tendsto_nhdsWithin_iff.2 ⟨(continuousWithinAt_id.prodMk (hxc b ⟨hab, hbp⟩)).tendsto,
      by filter_upwards [self_mem_nhdsWithin] with t ht using hD (hx.mem t ht)⟩).eventually
      (hD'.mem_nhdsWithin hbD')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hlt : max a (b - ε / 2) < b := max_lt hab' (by linarith)
  refine (csInf_le hbelow (?_ : max a (b - ε / 2) ∈ J)).not_gt hlt
  refine ⟨⟨le_max_left _ _, hlt.le.trans hbp⟩, fun s hs ↦ ?_⟩
  rcases lt_or_ge s b with h | h
  · refine hball ⟨?_, (le_max_left _ _).trans hs.1, hs.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 h)]
    linarith [(le_max_right a (b - ε / 2)).trans hs.1]
  · exact hbmem.2 s ⟨h, hs.2⟩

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
