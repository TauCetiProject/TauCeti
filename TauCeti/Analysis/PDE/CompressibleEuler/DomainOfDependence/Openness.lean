/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Order.Interval.Set.Piecewise

/-!
# Openness and idempotence of domains of dependence

Let `κ = (c, v)` be a continuous sound-cone field with `c > 0` on a relatively open subset `D` of
the half-space `[t₀, ∞) × E`, with `E` finite-dimensional. The future domain of dependence in `D` of
an open subset of the initial slice is again relatively open in the half-space. Indeed the causal
past of one of its points `p` is compact and meets the initial slice in the open set, and by upper
semicontinuity the causal pasts of the points near `p` stay in a compact neighbourhood of it. Hence
the past-inextendible causal curves ending at these points reach the initial slice, in the open set.

For every cone field and every subset `S` of the initial slice, the domain of dependence `D⁺_D(S)`
contains the causal pasts of its points, and its points still depend on `S` when the curves have to
stay in it: `D⁺_{D⁺_D(S)}(S) = D⁺_D(S)`.

## Main results

* `TauCeti.CompressibleEuler.isHalfSpaceDomain_futureDomainOfDependence`: openness.
* `TauCeti.CompressibleEuler.causalPast_subset_futureDomainOfDependence`: domains of dependence are
  past-closed.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_futureDomainOfDependence`: idempotence in
  the ambient set, `D⁺_{D⁺_D(S)}(S) = D⁺_D(S)`.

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
  {κ : ℝ × E → ℝ × E} {D S : Set (ℝ × E)} {p q : ℝ × E} {t₀ : ℝ}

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
  -- An open set `W ⊇ J⁻(p)` whose points at times at least `t₀` lie in `D`, and over `A` on the
  -- initial slice.
  obtain ⟨W, hW, hKW, hWD⟩ := hD.exists_isOpen_superset hA causalPast_subset fun q hq hq₀ ↦
    (causalPast_inter_singleton_prod_subset hD.subset hS hp ⟨hq, hq₀, mem_univ _⟩).2
  -- The causal pasts of the points near `p` lie in a compact set `C ⊆ W ∩ D`.
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  set C := cthickening r (causalPast κ D p) ∩ Ici t₀ ×ˢ univ
  have hC : IsCompact C := hK.cthickening.inter_right (isClosed_Ici.prod isClosed_univ)
  have hCD : C ⊆ D := fun q hq ↦ (hWD q (hrW hq.1) hq.2.1).1
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hκ.mono hCD)
  filter_upwards [nhdsWithin_le_nhds (upperHemicontinuousAt_causalPast hD.isLocallyClosed hD.subset
    hκ hS hp _ (cthickening_mem_nhdsSet _ hr)),
    hD.mem_nhdsWithin (futureDomainOfDependence_subset hp)] with q hq hqD
  have hqC : causalPast κ D q ⊆ C := fun z hz ↦
    ⟨subset_of_mem_nhdsSet hq hz, hD.subset (causalPast_subset hz)⟩
  refine mem_futureDomainOfDependence_of_causalPast_inter_subset (t₀ := t₀) hqD
    (fun J x hx hinext ↦ ?_) fun z hz ↦
      ⟨hz.2.1, (hWD z (hrW (hqC hz.1).1) (hqC hz.1).2.1).2 hz.2.1⟩
  exact hinext.left_mem_of_isComplete hD hκ hc hx hC.isComplete hCD
    (fun t ht ↦ hqC (hx.mem_causalPast ht)) (M := B + B) fun t ht ↦
      have hBt := hB _ (hqC (hx.mem_causalPast ht))
      add_le_add ((norm_snd_le _).trans hBt)
        ((Real.le_norm_self _).trans ((norm_fst_le _).trans hBt))

/-! ### Past-closedness and idempotence -/

/-- If `p` depends on a subset `S` of the slice at the time `t₀`, then so does every point of the
causal past of `p` which is not before this time. -/
theorem mem_futureDomainOfDependence_of_mem_causalPast (hS : S ⊆ {t₀} ×ˢ univ)
    (hp : p ∈ futureDomainOfDependence κ D S) (hq : q ∈ causalPast κ D p) (hq₀ : t₀ ≤ q.1) :
    q ∈ futureDomainOfDependence κ D S := by
  refine mem_futureDomainOfDependence.2 ⟨causalPast_subset hq, fun J y hy hinext ↦ ?_⟩
  -- Continue `y` from `q` to `p`. A past-inextendible extension `w` reaches the time `t₀` in `S`.
  obtain ⟨z, hz, hzy⟩ := hy.exists_extension_of_mem_causalPast hq
  obtain ⟨J', w, hJ', hwz, hw, hwi⟩ := hz.exists_isPastInextendible
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J' w hw hwi
  obtain rfl : t = t₀ := (hS htS).1
  have hsub : J ⊆ J' := subset_union_left.trans hJ'
  have hwy : EqOn w y J := fun s hs ↦ (hwz (.inl hs)).trans (hzy hs)
  -- The part of `w` up to the time of `q` extends `y`, so it is `y`.
  have hwq := hw.toIsCausalCurve.isPastCausalCurve (hsub hy.isGreatest.1)
  rw [(hwy hy.isGreatest.1).trans hy.apply_fst] at hwq
  have hJ : J' ∩ Iic q.1 = J := isPastInextendible_iff.1 hinext _ w hwq
    (subset_inter hsub fun s hs ↦ hy.isGreatest.2 hs) hwy
  have htJ : t ∈ J := hJ ▸ ⟨ht, hq₀⟩
  exact ⟨t, htJ, hwy htJ ▸ htS⟩

/-- **Domains of dependence are past-closed.** Let `D` lie in the half-space `[t₀, ∞) × E`. The
causal past of a point which depends on a subset `S` of the initial slice consists of points which
depend on `S`. -/
theorem causalPast_subset_futureDomainOfDependence (hD : D ⊆ Ici t₀ ×ˢ univ)
    (hS : S ⊆ {t₀} ×ˢ univ) (hp : p ∈ futureDomainOfDependence κ D S) :
    causalPast κ D p ⊆ futureDomainOfDependence κ D S := fun _ hq ↦
  mem_futureDomainOfDependence_of_mem_causalPast hS hp hq (hD (causalPast_subset hq)).1

/-- The part of a past-inextendible past causal curve before one of its times `τ` is a
past-inextendible past causal curve ending at `(τ, x τ)`. -/
theorem IsPastInextendible.inter_Iic {J : Set ℝ} {x : ℝ → E} (hx : IsPastCausalCurve κ D p J x)
    (hinext : IsPastInextendible κ D p J x) {τ : ℝ} (hτ : τ ∈ J) :
    IsPastInextendible κ D (τ, x τ) (J ∩ Iic τ) x := by
  refine isPastInextendible_iff.2 fun J' y hy hsub hyx ↦ ?_
  -- Follow `y` up to the time `τ` and `x` afterwards. This extends `x`, so it lives on `J`.
  set z : ℝ → E := fun t ↦ if t ≤ τ then y t else x t
  have hzy : EqOn z y J' := fun t ht ↦ ite_eq_left (hy.isGreatest.2 ht)
  have hzx : EqOn z x (J ∩ Ici τ) :=
    (eqOn_ite_le_Ici (f := y) (g := x) hy.apply_fst).mono inter_subset_right
  have hz : IsPastCausalCurve κ D p (J' ∪ (J ∩ Ici τ)) z :=
    ⟨(hy.toIsCausalCurve.congr hzy).union
      ((hx.toIsCausalCurve.restrict (hx.ordConnected.inter ordConnected_Ici) inter_subset_left
        (fun t ht ↦ hx.mem t ht.1) fun _ _ ↦ rfl).congr hzx) hy.isGreatest
      ⟨⟨hτ, le_rfl⟩, fun _ ht ↦ ht.2⟩,
      ⟨.inr ⟨hx.isGreatest.1, hx.isGreatest.2 hτ⟩, fun t ht ↦ ht.elim
        (fun h ↦ (hy.isGreatest.2 h).trans (hx.isGreatest.2 hτ)) fun h ↦ hx.isGreatest.2 h.1⟩,
      (hzx ⟨hx.isGreatest.1, hx.isGreatest.2 hτ⟩).trans hx.apply_fst⟩
  have hJ : J' ∪ (J ∩ Ici τ) = J := isPastInextendible_iff.1 hinext _ _ hz
    (fun t ht ↦ (le_total t τ).elim (fun h ↦ .inl (hsub ⟨ht, h⟩)) fun h ↦ .inr ⟨ht, h⟩)
    fun t ht ↦ (le_total t τ).elim (fun h ↦ (hzy (hsub ⟨ht, h⟩)).trans (hyx ⟨ht, h⟩))
      fun h ↦ hzx ⟨ht, h⟩
  exact Subset.antisymm (fun t ht ↦ ⟨hJ ▸ Or.inl ht, hy.isGreatest.2 ht⟩) hsub

/-- **Dependence through a domain of dependence.** A point of `D` depends on `S` in `D` if every
past-inextendible causal curve in `D` ending at it passes through a point that depends on `S`. -/
theorem mem_futureDomainOfDependence_of_forall_exists_mem (hp : p ∈ D)
    (h : ∀ (J : Set ℝ) (x : ℝ → E), IsPastCausalCurve κ D p J x → IsPastInextendible κ D p J x →
      ∃ τ ∈ J, (τ, x τ) ∈ futureDomainOfDependence κ D S) :
    p ∈ futureDomainOfDependence κ D S := by
  refine mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
  obtain ⟨τ, hτ, hτS⟩ := h J x hx hinext
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hτS).2 _ x
    (hx.toIsCausalCurve.isPastCausalCurve hτ) (hinext.inter_Iic hx hτ)
  exact ⟨t, ht.1, htS⟩

/-- **Idempotence in the ambient set.** Let `S` be a subset of the initial slice. Every point of
`D⁺_D(S)` still depends on `S` when the curves have to stay in `D⁺_D(S)`:
`D⁺_{D⁺_D(S)}(S) = D⁺_D(S)`. -/
theorem futureDomainOfDependence_futureDomainOfDependence (hS : S ⊆ {t₀} ×ˢ univ) :
    futureDomainOfDependence κ (futureDomainOfDependence κ D S) S =
      futureDomainOfDependence κ D S := by
  refine futureDomainOfDependence_subset.antisymm fun p hp ↦
    mem_futureDomainOfDependence.2 ⟨hp, fun J x hx hinext ↦ ?_⟩
  -- Extend `x` in `D`. The extension `y` reaches the time `t₀` in `S`, and from this time on it
  -- stays in `D⁺_D(S)`, so it is `x` there.
  obtain ⟨J', y, hJ', hyx, hy, hyi⟩ :=
    (hx.mono futureDomainOfDependence_subset (eqOn_refl _ _)).exists_isPastInextendible
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J' y hy hyi
  obtain rfl : t = t₀ := (hS htS).1
  have hJ : J' ∩ Ici t = J := isPastInextendible_iff.1 hinext _ y
    (hy.restrict (hy.ordConnected.inter ordConnected_Ici) inter_subset_left
      ⟨hy.isGreatest.1, le_fst_of_mem_futureDomainOfDependence hS hp⟩
      (fun s hs ↦ mem_futureDomainOfDependence_of_mem_causalPast hS hp
        (hy.mem_causalPast hs.1) hs.2) fun _ _ ↦ rfl)
    (subset_inter hJ' fun s hs ↦ le_fst_of_mem_futureDomainOfDependence hS (hx.mem s hs)) hyx
  have htJ : t ∈ J := hJ ▸ ⟨ht, self_mem_Ici⟩
  exact ⟨t, htJ, hyx htJ ▸ htS⟩

end TauCeti.CompressibleEuler
