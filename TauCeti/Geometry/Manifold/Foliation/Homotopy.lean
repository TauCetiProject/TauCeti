/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Holonomy.Basic
public import TauCeti.Geometry.Manifold.Foliation.LeafwiseHomotopy
public import TauCeti.Geometry.Manifold.Foliation.Sliding.Existence
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Leafwise homotopy invariance of holonomy germs

For a foliation of class at least one on a manifold modelled on a finite-dimensional real space
without boundary, leafwise homotopic paths (`TauCeti.Foliation.IsLeafwiseHomotopy`) ending at an
interior point of a transversal have the same holonomy germ
(`TauCeti.Foliation.IsSliding.germ_eq_of_isLeafwiseHomotopy`), so under these conditions the
holonomy germ of a leafwise path depends only on its leafwise homotopy class.

The proof shows that the germ is locally constant along the homotopy. Cover the path `Ψ s` by
finitely many foliation charts, each used on a compact set of times. Near each point of `Ψ s` in two
of these charts, two points lie in the same plaque of one chart exactly when they lie in the same
plaque of the other. By compactness of `[0, 1]`, for `s'` close to `s` the point `Ψ s' t` is, at
every time `t`, as close to `Ψ s t` as this requires. Hence the argument that proves uniqueness of
holonomy germs (`TauCeti.Foliation.IsSliding.eventually_snd_eq_one`) also compares slidings of
`Ψ s` and `Ψ s'`. Every path of the homotopy has a sliding (`TauCeti.Foliation.exists_isSliding`).

## Main results

* `TauCeti.Foliation.IsSliding.germ_eq_of_isLeafwiseHomotopy`: slidings of leafwise homotopic paths
  to a transversal have the same holonomy germ.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2,
  arXiv:math/0504095v2, p. 8.
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 2.
-/

public section

noncomputable section

open Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}

/-- Let the open sets `W i` cover the points `Ψ s t` of a leafwise homotopy, for `t` in a compact
set `K` of times. Once `s'` is close enough to `s`, the points `Ψ s t` and `Ψ s' t` lie in a common
`W i` for every `t ∈ K`. -/
private theorem IsLeafwiseHomotopy.eventually_forall_exists_mem {Ψ : ℝ → ℝ → M}
    {γ₀ γ₁ : ℝ → M} (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) {α : Type*} {W : α → Set M}
    (hW : ∀ i, IsOpen (W i)) {K : Set unitInterval} (hK : IsCompact K) {s : unitInterval}
    (hcov : ∀ t ∈ K, ∃ i, Ψ s t ∈ W i) :
    ∀ᶠ s' : unitInterval in 𝓝 s, ∀ t ∈ K, ∃ i, Ψ s t ∈ W i ∧ Ψ s' t ∈ W i := by
  have hcont : Continuous fun p : unitInterval × unitInterval ↦ Ψ p.1 p.2 :=
    hΨ.continuousOn_uncurry.comp_continuous (continuous_subtypeVal.prodMap continuous_subtypeVal)
      fun p ↦ ⟨p.1.property, p.2.property⟩
  -- The tube lemma, over the compact set of times.
  refine hK.eventually_forall_of_forall_eventually fun t ht ↦ ?_
  obtain ⟨i, hi⟩ := hcov t ht
  have ho := (hW i).mem_nhds hi
  filter_upwards [hcont.continuousAt.preimage_mem_nhds ho,
    (hcont.comp (continuous_const.prodMk continuous_snd) :
      Continuous fun p : unitInterval × unitInterval ↦ Ψ s p.2).continuousAt.preimage_mem_nhds
      ho] with p hp hp'
  exact ⟨i, hp', hp⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N₀ N₁ : Type*} [TopologicalSpace N₀] [TopologicalSpace N₁] [ChartedSpace HN N₁]
  {ι₀ : N₀ → M} {ι₁ : N₁ → M} {γ γ' : ℝ → M} {z₀ : N₀} {U V : Set N₀} {Γ Δ : N₀ → ℝ → M}
  {h g : N₀ → N₁}

/-- The holonomy germ is locally constant along a leafwise homotopy: for `s'` close enough to `s`,
all slidings of `Ψ s` and of `Ψ s'` from `ι₀` to a transversal `ι₁` have the same endpoint germ. -/
private theorem IsLeafwiseHomotopy.eventually_germ_eq [FiniteDimensional ℝ E] [I.Boundaryless]
    {Ψ : ℝ → ℝ → M} (hn : 1 ≤ n) (hΨ : F.IsLeafwiseHomotopy Ψ γ γ') {m : ℕ∞ω}
    (hι : F.IsTransversal J m ι₁) (hm : m ≠ 0) (z₁ : N₁) (s : unitInterval) :
    ∀ᶠ s' : unitInterval in 𝓝 s, ∀ {U V : Set N₀} {Γ Δ : N₀ → ℝ → M} {h g : N₀ → N₁},
      F.IsSliding ι₀ ι₁ (Ψ s) z₀ U Γ h → F.IsSliding ι₀ ι₁ (Ψ s') z₀ V Δ g →
        (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  have := hι.finiteDimensional hm z₁
  have hΨs : Continuous fun t : unitInterval ↦ Ψ s t :=
    continuousOn_iff_continuous_domRestrict.1 (hΨ.isLeafwisePath s s.property).continuousOn
  -- Around each time `t`, the path `Ψ s` stays in a foliation chart `φ t` on a compact set `K t`.
  choose φ _ hφ hφt _ _ using fun t : unitInterval ↦ F.exists_isFoliationChart (m := 1) le_rfl
    (by simpa using hn) (finrank_fin_fun ℝ) (hι.finrank_fin_fun_add_eq hm z₁)
    (BoundarylessManifold.isInteriorPoint (x := Ψ s t))
  choose K hKt hK hKφ using fun t ↦
    exists_mem_nhds_isCompact_mapsTo hΨs ((φ t).open_source.mem_nhds (hφt t))
  -- Finitely many of the sets `K t` cover the times.
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun t ↦ interior (K t))
    fun t _ ↦ interior_mem_nhds.2 (hKt t)
  -- On `K i ∩ K j`, both paths lie in an open set on which the charts have the same plaques.
  have hclose : ∀ᶠ s' : unitInterval in 𝓝 s, ∀ i j : T, ∀ t ∈ K i ∩ K j,
      ∃ W : {W : Set M // IsOpen W ∧ W ⊆ (φ i).source ∧
        ∀ x ∈ W, ∀ y ∈ W, (φ i x).2 = (φ i y).2 ↔ (φ j x).2 = (φ j y).2},
      Ψ s t ∈ W.val ∧ Ψ s' t ∈ W.val := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      hΨ.eventually_forall_exists_mem (fun W ↦ W.property.1) ((hK i).inter (hK j)) fun t ht ↦ ?_
    obtain ⟨W, hW, hWiff⟩ :=
      (hφ i).exists_mem_nhds_snd_eq_iff (hφ j) le_rfl le_rfl (hKφ i ht.1) (hKφ j ht.2)
    exact ⟨⟨interior W ∩ (φ i).source, isOpen_interior.inter (φ i).open_source, inter_subset_right,
      fun x hx y hy ↦ hWiff x (interior_subset hx.1) y (interior_subset hy.1)⟩,
      mem_interior_iff_mem_nhds.2 hW, hKφ i ht.1⟩
  filter_upwards [hclose] with s' hs' U V Γ Δ h g hs hsl
  have hsrc (i : T) (t : unitInterval) (ht : t ∈ interior (K i)) :
      Ψ s t ∈ (φ i).source ∧ Ψ s' t ∈ (φ i).source :=
    have ⟨W, hW, hW'⟩ := hs' i i t ⟨interior_subset ht, interior_subset ht⟩
    ⟨W.property.2.1 hW, W.property.2.1 hW'⟩
  have hcov : ⋃ i : T, interior (K i) = univ := iUnion_eq_univ_iff.2 fun t ↦ by
    simpa using hT (mem_univ t)
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hcov 1
  refine hs.germ_eq_of_eventually_snd_eq hsl hι hm (hφ i) one_ne_zero
    ((hΨ.apply_one s s.property).trans (hΨ.apply_one s' s'.property).symm) (hsrc i 1 hi).1
    (hs.eventually_snd_eq_one (fun i : T ↦ hφ i) one_ne_zero hsl (fun _ ↦ isOpen_interior) hcov
      hsrc (fun i j t ht ↦ ?_) hi)
  obtain ⟨W, hW, hW'⟩ := hs' i j t ⟨interior_subset ht.1, interior_subset ht.2⟩
  filter_upwards [hs.eventually_apply_mem t (W.property.1.mem_nhds hW),
    hsl.eventually_apply_mem t (W.property.1.mem_nhds hW')] with z hz hz'
  exact (W.property.2.2 _ hz _ hz').1

/-- **Leafwise homotopy invariance of holonomy germs.** On a manifold modelled on a
finite-dimensional real space without boundary, let `Γ` and `Δ` slide the leafwise paths `γ`
and `γ'` of a foliation of class at least one from `ι₀` to a transversal `ι₁`, with endpoint maps
`h` and `g`, and let `γ` end at an interior point `ι₁ (h z₀)` of `ι₁`. If `γ` and `γ'` are leafwise
homotopic with fixed ends, then `h` and `g` have the same germ at `z₀`: the holonomy germ of a
leafwise path depends only on its leafwise homotopy class. -/
theorem IsSliding.germ_eq_of_isLeafwiseHomotopy [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold J 1 N₁] {Ψ : ℝ → ℝ → M} (hn : 1 ≤ n) (hΨ : F.IsLeafwiseHomotopy Ψ γ γ')
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hs' : F.IsSliding ι₀ ι₁ γ' z₀ V Δ g) {m : ℕ∞ω}
    (hι : F.IsTransversal J m ι₁) (hm : m ≠ 0) (hz : J.IsInteriorPoint (h z₀)) :
    (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  -- Every path of the homotopy slides from `ι₀` to `ι₁`.
  have h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z := by
    have hι₀ : ContinuousOn ι₀ U := (hs.continuousOn_apply (left_mem_Icc.2 zero_le_one)).congr
      fun z hz ↦ (hs.apply_zero z hz).symm
    filter_upwards [hs.isOpen.mem_nhds hs.mem] with z hz
    exact hι₀.continuousAt (hs.isOpen.mem_nhds hz)
  choose U' Γ' h' hsl _ using fun s : unitInterval ↦
    exists_isSliding hn (hΨ.isLeafwisePath s s.property) h₀
      ((hΨ.apply_zero s s.property).trans hs.path_zero)
      (hι.of_le (ENat.one_le_iff_ne_zero_withTop.2 hm))
      ((hΨ.apply_one s s.property).trans hs.path_one) hz
  -- Their endpoint germs are locally constant in the homotopy parameter, hence constant.
  have hloc : IsLocallyConstant fun s ↦ (h' s : Germ (𝓝 z₀) N₁) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s ↦
      (hΨ.eventually_germ_eq hn hι hm (h z₀) s).mono fun s' he ↦ (he (hsl s) (hsl s')).symm
  exact ((hs.congr_path hΨ.eqOn_zero.symm).germ_eq_of_isSliding (hsl 0) hn hι hm).trans
    ((hloc.apply_eq_of_preconnectedSpace 0 1).trans
      ((hsl 1).germ_eq_of_isSliding (hs'.congr_path hΨ.eqOn_one.symm) hn hι hm))

end TauCeti.Foliation
