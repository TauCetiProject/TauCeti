/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CausalPast
public import TauCeti.Analysis.PDE.HalfSpaceDomain
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.CausalPast
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Openness and idempotence of domains of dependence

Let `κ` be a continuous sound-cone field on a locally closed subset `D` of the half-space
`[t₀, ∞) × E`, with `E` finite-dimensional, in which causal curves can be continued into the past
from every point after the time `t₀`. The future domain of dependence in `D` of an open subset of
the initial slice is relatively open in `D`. If `κ = (c, v)` with `c > 0` and `D` is relatively open
in the half-space, then causal curves can be continued by straight segments, and the domain of
dependence is relatively open in the half-space. Indeed the causal
past of one of its points `p` is compact and meets the initial slice in the open set, and by upper
semicontinuity the causal pasts of the points near `p` stay in a compact neighbourhood of it. Hence
the past-inextendible causal curves ending at these points reach the initial slice, in the open set.

For every cone field and every subset `S` of the initial slice, the domain of dependence `D⁺_D(S)`
contains the causal pasts of its points, and its points still depend on `S` when the curves have to
stay in it: `D⁺_{D⁺_D(S)}(S) = D⁺_D(S)`. Moreover a point of `D` depends on `S` as soon as every
past-inextendible causal curve ending at it passes through `D⁺_D(S)`.

## Main results

* `TauCeti.CompressibleEuler.futureDomainOfDependence_mem_nhdsWithin`: openness relative to `D`.
* `TauCeti.CompressibleEuler.isHalfSpaceDomain_futureDomainOfDependence`: openness relative to the
  half-space.
* `TauCeti.CompressibleEuler.causalPast_subset_futureDomainOfDependence`: domains of dependence are
  past-closed.
* `TauCeti.CompressibleEuler.mem_futureDomainOfDependence_of_forall_exists_mem`: dependence through
  a domain of dependence.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_futureDomainOfDependence`: idempotence in
  the ambient set, `D⁺_{D⁺_D(S)}(S) = D⁺_D(S)`.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_eq_of_subset`: adding to a set `T` points
  which depend on it does not change the domain of dependence.
* `TauCeti.CompressibleEuler.futureDomainOfDependence_futureDomainOfDependence_of_subset`: if `T`
  lies in the initial slice, the domain of dependence of the enlarged set is idempotent as well.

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
  {κ : ℝ × E → ℝ × E} {D S T : Set (ℝ × E)} {p q : ℝ × E} {t₀ : ℝ}

/-- **Domains of dependence are relatively open.** Let `κ` be a continuous cone field on a locally
closed subset `D` of `[t₀, ∞) × E`, with `E` finite-dimensional, such that every point of `D` after
the time `t₀` is the end of a past causal curve in `D` which starts earlier. Let `A ⊆ E` be open.
Then the domain of dependence in `D` of `{t₀} × A` is relatively open in `D`. -/
theorem futureDomainOfDependence_mem_nhdsWithin [FiniteDimensional ℝ E] (hDc : IsLocallyClosed D)
    (hD : D ⊆ Ici t₀ ×ˢ univ) (hκ : ContinuousOn κ D)
    (hext : ∀ q ∈ D, t₀ < q.1 → ∃ a < q.1, ∃ y, IsPastCausalCurve κ D q (Icc a q.1) y) {A : Set E}
    (hA : IsOpen A) (hp : p ∈ futureDomainOfDependence κ D ({t₀} ×ˢ A)) :
    futureDomainOfDependence κ D ({t₀} ×ˢ A) ∈ 𝓝[D] p := by
  have := FiniteDimensional.proper ℝ E
  have hS : {t₀} ×ˢ A ⊆ {t₀} ×ˢ (univ : Set E) := prod_mono_right (subset_univ A)
  have hK := isCompact_causalPast hDc hD hκ hS hp
  obtain ⟨V, Z, hV, hZ, hDVZ⟩ := hDc
  -- An open set `V' ⊇ J⁻(p)` whose points after the time `t₀` lie in `V`, and whose points on the
  -- initial slice lie over `A`.
  obtain ⟨V', hV', hKV, hV'A⟩ := (hV.isHalfSpaceDomain_inter t₀).exists_isOpen_superset hA
    (K := causalPast κ D p)
    (fun q hq ↦ ⟨(hDVZ.subset (causalPast_subset hq)).1, hD (causalPast_subset hq)⟩)
    fun q hq h ↦ (causalPast_inter_singleton_prod_subset hD hS hp ⟨hq, h, mem_univ _⟩).2
  -- The causal pasts of the points near `p` lie in a compact set `C ⊆ V' ∩ D`.
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open hV' hKV
  set C := cthickening r (causalPast κ D p) ∩ (Z ∩ Ici t₀ ×ˢ univ)
  have hC : IsCompact C := hK.cthickening.inter_right (hZ.inter (isClosed_Ici.prod isClosed_univ))
  have hCA (q : ℝ × E) (hq : q ∈ C) := hV'A q (hrV hq.1) hq.2.2.1
  have hCD : C ⊆ D := fun q hq ↦ hDVZ.symm.subset ⟨(hCA q hq).1.1, hq.2.1⟩
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hκ.mono hCD)
  filter_upwards [nhdsWithin_le_nhds (upperHemicontinuousAt_causalPast ⟨V, Z, hV, hZ, hDVZ⟩ hD
    hκ hS hp _ (cthickening_mem_nhdsSet _ hr)), self_mem_nhdsWithin] with q hq hqD
  have hqC : causalPast κ D q ⊆ C := fun z hz ↦
    ⟨subset_of_mem_nhdsSet hq hz, (hDVZ.subset (causalPast_subset hz)).2, hD (causalPast_subset hz)⟩
  refine mem_futureDomainOfDependence_of_causalPast_inter_subset (t₀ := t₀) hqD
    (fun J x hx hinext ↦ ?_) fun z hz ↦ ⟨hz.2.1, (hCA z (hqC hz.1)).2 hz.2.1⟩
  exact hinext.left_mem_of_forall_exists hD hext hx hC.isComplete hCD
    (fun t ht ↦ hqC (hx.mem_causalPast ht)) (M := B + B) fun t ht ↦
      have hBt := hB _ (hqC (hx.mem_causalPast ht))
      add_le_add ((norm_snd_le _).trans hBt)
        ((Real.le_norm_self _).trans ((norm_fst_le _).trans hBt))

/-- **Domains of dependence in half-space domains are open.** Let `κ = (c, v)` be a continuous cone
field with `c > 0` on a half-space domain `D ⊆ [t₀, ∞) × E`, with `E` finite-dimensional, and let
`A ⊆ E` be open. Then the domain of dependence in `D` of `{t₀} × A` is a half-space domain. -/
theorem isHalfSpaceDomain_futureDomainOfDependence [FiniteDimensional ℝ E]
    (hD : IsHalfSpaceDomain t₀ D) (hκ : ContinuousOn κ D) (hc : ∀ q ∈ D, 0 < (κ q).1) {A : Set E}
    (hA : IsOpen A) : IsHalfSpaceDomain t₀ (futureDomainOfDependence κ D ({t₀} ×ˢ A)) := by
  refine isHalfSpaceDomain_iff_mem_nhdsWithin.2
    ⟨futureDomainOfDependence_subset.trans hD.subset, fun p hp ↦ ?_⟩
  refine nhdsWithin_le_of_mem (hD.mem_nhdsWithin (futureDomainOfDependence_subset hp)) <|
    futureDomainOfDependence_mem_nhdsWithin hD.isLocallyClosed hD.subset hκ (fun q hq hqt ↦
      exists_lt_isPastCausalCurve_Icc (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hq hqt)) (hκ q hq)
        (hc q hq)) hA hp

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

/-! ### Changing the data -/

/-- If the points of `S` in `D` depend on `T`, then every point which depends on `S` depends
on `T`. -/
theorem futureDomainOfDependence_subset_of_inter_subset
    (hST : D ∩ S ⊆ futureDomainOfDependence κ D T) :
    futureDomainOfDependence κ D S ⊆ futureDomainOfDependence κ D T := fun p hp ↦ by
  refine mem_futureDomainOfDependence_of_forall_exists_mem
    (futureDomainOfDependence_subset hp) fun J x hx hinext ↦ ?_
  obtain ⟨t, ht, htS⟩ := (mem_futureDomainOfDependence.1 hp).2 J x hx hinext
  exact ⟨t, ht, hST ⟨hx.mem t ht, htS⟩⟩

/-- Let `S` contain the points of `T` in `D`, and let the points of `S` in `D` depend on `T`. Then
`S` and `T` have the same domain of dependence in `D`. For example, `T` is the slice at the initial
time, and `S` consists of the initial slice of `D` and a hypersurface whose points depend on it. -/
theorem futureDomainOfDependence_eq_of_subset (hTS : D ∩ T ⊆ S)
    (hST : D ∩ S ⊆ futureDomainOfDependence κ D T) :
    futureDomainOfDependence κ D S = futureDomainOfDependence κ D T := by
  refine (futureDomainOfDependence_subset_of_inter_subset hST).antisymm fun p hp ↦
    mem_futureDomainOfDependence.2 ⟨futureDomainOfDependence_subset hp, fun J x hx hinext ↦ ?_⟩
  obtain ⟨t, ht, htT⟩ := (mem_futureDomainOfDependence.1 hp).2 J x hx hinext
  exact ⟨t, ht, hTS ⟨hx.mem t ht, htT⟩⟩

/-- **Idempotence for data which depend on a part of the slice.** Let `T` lie in the slice at the
time `t₀`, let `S` contain the points of `T` in `D`, and let the points of `S` in `D` depend on `T`.
Every point of `D⁺_D(S)` still depends on `S` when the curves have to stay in `D⁺_D(S)`. Here `S`
need not lie in the slice, as it has to in `futureDomainOfDependence_futureDomainOfDependence`. -/
theorem futureDomainOfDependence_futureDomainOfDependence_of_subset (hT : T ⊆ {t₀} ×ˢ univ)
    (hTS : D ∩ T ⊆ S) (hST : D ∩ S ⊆ futureDomainOfDependence κ D T) :
    futureDomainOfDependence κ (futureDomainOfDependence κ D S) S =
      futureDomainOfDependence κ D S := by
  have hidem := futureDomainOfDependence_futureDomainOfDependence (κ := κ) (D := D) hT
  rw [futureDomainOfDependence_eq_of_subset hTS hST, futureDomainOfDependence_eq_of_subset
    ((inter_subset_inter_left _ futureDomainOfDependence_subset).trans hTS)
    (inter_subset_left.trans hidem.ge), hidem]

end TauCeti.CompressibleEuler
