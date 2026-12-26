/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Openness and idempotence of domains of dependence

Let `κ = (c, v)` be a continuous sound-cone field with `c > 0` on a relatively open subset `D` of
the half-space `[t₀, ∞) × E`, with `E` finite-dimensional. The future domain of dependence in `D` of
an open subset of the initial slice is again relatively open in the half-space. Indeed the causal
past of one of its points `p` is compact and meets the initial slice in the open set, and by upper
semicontinuity the causal pasts of the points near `p` stay in a compact neighbourhood of it. Hence
the past-inextendible causal curves ending at these points reach the initial slice, in the open set.

For every cone field the domain of dependence contains the causal pasts of its points, and it is its
own domain of dependence.

## Main results

* `TauCeti.CompressibleEuler.isHalfSpaceDomain_futureDomainOfDependence`: openness.
* `TauCeti.CompressibleEuler.causalPast_subset_futureDomainOfDependence`: domains of dependence are
  past-closed.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_futureDomainOfDependence`: idempotence.

## References

* Ettore Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. 22 (2019), §3: domains of
  dependence of closed achronal sets.
* Ettore Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) (arXiv:1709.06494), Definition 2.17: domains of dependence for cone structures.
-/

public section

open Set Filter Topology Metric

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p : ℝ × E} {t₀ : ℝ}

/-- **Domains of dependence are open.** Let `κ = (c, v)` be a continuous cone field with `c > 0` on
a half-space domain `D ⊆ [t₀, ∞) × E`, with `E` finite-dimensional, and let `A ⊆ E` be open. Then
the domain of dependence in `D` of `{t₀} × A` is a half-space domain. -/
theorem isHalfSpaceDomain_futureDomainOfDependence [FiniteDimensional ℝ E]
    (hD : IsHalfSpaceDomain t₀ D) (hκ : ContinuousOn κ D) (hc : ∀ q ∈ D, 0 < (κ q).1) {A : Set E}
    (hA : IsOpen A) : IsHalfSpaceDomain t₀ (futureDomainOfDependence κ D ({t₀} ×ˢ A)) := by
  have := FiniteDimensional.proper ℝ E
  have hS : {t₀} ×ˢ A ⊆ {t₀} ×ˢ (univ : Set E) := prod_mono_right (subset_univ A)
  refine isHalfSpaceDomain_iff_mem_nhdsWithin.2
    ⟨futureDomainOfDependence_subset.trans hD.subset, fun p hp ↦ ?_⟩
  have hK := isCompact_causalPast hD.isLocallyClosed hD.subset hκ hS hp
  -- The causal past of `p` lies in the open set `W` of points which are in `D` if they are not
  -- before the time `t₀`, and over `A` if they are on the initial slice.
  obtain ⟨V, hV, hVD⟩ := isHalfSpaceDomain_def.1 hD
  set W := V ∩ ({q | q.1 ≠ t₀} ∪ Prod.snd ⁻¹' A)
  have hW : IsOpen W := hV.inter
    ((isOpen_ne_fun continuous_fst continuous_const).union (hA.preimage continuous_snd))
  have hKW : causalPast κ D p ⊆ W := fun q hq ↦ by
    refine ⟨(hVD.subset (causalPast_subset hq)).1, or_iff_not_imp_left.2 fun hq₀ ↦ ?_⟩
    exact (causalPast_inter_singleton_prod_subset hD.subset hS hp
      ⟨hq, not_not.1 hq₀, mem_univ _⟩).2
  -- The causal pasts of the points near `p` lie in a compact set `C ⊆ W ∩ D`.
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  set C := cthickening r (causalPast κ D p) ∩ Ici t₀ ×ˢ univ
  have hC : IsCompact C := hK.cthickening.inter_right (isClosed_Ici.prod isClosed_univ)
  have hCD : C ⊆ D := fun q hq ↦ hVD.superset ⟨(hrW hq.1).1, hq.2⟩
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hκ.mono hCD)
  filter_upwards [nhdsWithin_le_nhds (upperHemicontinuousAt_causalPast hD.isLocallyClosed hD.subset
    hκ hS hp _ (cthickening_mem_nhdsSet _ hr)),
    hD.mem_nhdsWithin (futureDomainOfDependence_subset hp)] with q hq hqD
  have hqC : causalPast κ D q ⊆ C := fun z hz ↦
    ⟨subset_of_mem_nhdsSet hq hz, hD.subset (causalPast_subset hz)⟩
  refine mem_futureDomainOfDependence_of_causalPast_inter_subset (t₀ := t₀) hqD
    (fun J x hx hinext ↦ ?_) fun z hz ↦
      ⟨hz.2.1, (hrW (hqC hz.1).1).2.resolve_left (not_not.2 hz.2.1)⟩
  exact hinext.left_mem_of_isComplete hD hκ hc hx hC.isComplete hCD
    (fun t ht ↦ hqC (hx.mem_causalPast ht)) (M := B + B) fun t ht ↦
      have hBt := hB _ (hqC (hx.mem_causalPast ht))
      add_le_add ((norm_snd_le _).trans hBt)
        ((Real.le_norm_self _).trans ((norm_fst_le _).trans hBt))

/-- **Domains of dependence are past-closed.** The causal past of a point which depends on a subset
`S` of the initial slice consists of points which depend on `S`. -/
theorem causalPast_subset_futureDomainOfDependence (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hS : S ⊆ {t₀} ×ˢ univ) (hp : p ∈ futureDomainOfDependence κ D S) :
    causalPast κ D p ⊆ futureDomainOfDependence κ D S := by
  intro q hq
  refine mem_futureDomainOfDependence.2 ⟨causalPast_subset hq, fun J y hy hinext ↦ ?_⟩
  -- Continue `y` from `q` to `p`.
  have hqp := fst_le_of_mem_causalPast hq
  obtain ⟨z, hz, hzy⟩ := hy.exists_extension_of_mem_causalPast hq
  -- Its past-inextendible extension reaches the time `t₀` in `S`, and `y` does so with it.
  obtain ⟨J', w, hJ', hwz, hw, hwi⟩ := hz.exists_isPastInextendible
  obtain ⟨rfl, hwS⟩ := hwi.eq_Icc_and_mem_of_mem_futureDomainOfDependence hw hD hS hp
  have hwy : EqOn w y J := fun t ht ↦ (hwz (.inl ht)).trans (hzy ht)
  have hq₀ : t₀ ≤ q.1 := (hD (causalPast_subset hq)).1
  have hsub : J ⊆ Icc t₀ q.1 := fun t ht ↦ ⟨(hJ' (.inl ht)).1, hy.isGreatest.2 ht⟩
  have hJ : Icc t₀ q.1 = J := isPastInextendible_iff.1 hinext _ w
    ⟨hw.toIsCausalCurve.restrict ordConnected_Icc (Icc_subset_Icc_right hqp)
      (fun t ht ↦ hw.mem t ⟨ht.1, ht.2.trans hqp⟩) fun _ _ ↦ rfl, isGreatest_Icc hq₀,
      (hwy hy.isGreatest.1).trans hy.apply_fst⟩ hsub hwy
  have ht₀ : t₀ ∈ J := hJ ▸ ⟨le_rfl, hq₀⟩
  exact ⟨t₀, ht₀, hwy ht₀ ▸ hwS⟩

/-- **Idempotence.** The domain of dependence of a subset of the initial slice is its own domain of
dependence. -/
theorem futureDomainOfDependence_futureDomainOfDependence (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hS : S ⊆ {t₀} ×ˢ univ) :
    futureDomainOfDependence κ (futureDomainOfDependence κ D S) S =
      futureDomainOfDependence κ D S := by
  refine futureDomainOfDependence_subset.antisymm fun p hp ↦ ?_
  have h := futureDomainOfDependence_inter_subset futureDomainOfDependence_subset
    (fun q hq ↦ causalPast_subset_futureDomainOfDependence hD hS hq) ⟨hp, hp⟩
  refine mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
  obtain ⟨t, ht, htS, -⟩ := (mem_futureDomainOfDependence.1 h).2 J x hx hinext
  exact ⟨t, ht, htS⟩

end TauCeti.CompressibleEuler
