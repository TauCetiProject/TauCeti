/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Holonomy
public import TauCeti.Geometry.Manifold.Foliation.Sliding.Existence
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Leafwise homotopy invariance of holonomy germs

A leafwise homotopy from a leafwise path `γ₀` to a leafwise path `γ₁` is a family `Ψ s`,
`s ∈ [0, 1]`, of leafwise paths with the ends of `γ₀`, jointly continuous into the manifold, with
`Ψ 0 = γ₀` and `Ψ 1 = γ₁` (`TauCeti.Foliation.IsLeafwiseHomotopy`). Leafwise homotopy is
reflexive, symmetric and transitive. For a foliation of class at least one on a Hausdorff
σ-compact manifold modelled on a finite-dimensional real space without boundary, leafwise
homotopic paths ending at an interior point of a transversal have the same holonomy germ
(`TauCeti.Foliation.IsSliding.germ_eq_of_isLeafwiseHomotopy`), so under these conditions the
holonomy germ of a leafwise path depends only on its leafwise homotopy class.

The proof shows that the germ is locally constant along the homotopy. In a good foliation cover,
two points of the overlap of two charts lie in the same plaque of one chart exactly when they lie
in the same plaque of the other. Hence the argument that proves uniqueness of holonomy germs
(`TauCeti.Foliation.IsSliding.eventually_snd_eq_one`) compares slidings of two different paths
as soon as, at each time, both paths lie in a common chart of the cover
(`TauCeti.Foliation.IsGoodFoliationCover.germ_eq_of_isSliding`). By
compactness of `[0, 1]`, this holds for the paths `Ψ s` and `Ψ s'` when `s'` is close to `s`, and
every path of the homotopy has a sliding (`TauCeti.Foliation.exists_isSliding`).

## Main definitions

* `TauCeti.Foliation.IsLeafwiseHomotopy F Ψ γ₀ γ₁`: `Ψ` is a leafwise homotopy with fixed ends
  from `γ₀` to `γ₁`; see `TauCeti.Foliation.IsLeafwiseHomotopy.refl`,
  `TauCeti.Foliation.IsLeafwiseHomotopy.symm` and `TauCeti.Foliation.IsLeafwiseHomotopy.trans`.

## Main results

* `TauCeti.Foliation.IsGoodFoliationCover.germ_eq_of_isSliding`: slidings of two leafwise paths
  with the same ends that lie, at each time, in a common chart of a good cover have the same
  endpoint germ.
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

section IsLeafwiseHomotopy

variable (F) in
/-- A leafwise homotopy with fixed ends from the leafwise path `γ₀` to the leafwise path `γ₁`: the
paths `Ψ s`, for `s ∈ [0, 1]`, are leafwise paths from `γ₀ 0` to `γ₀ 1`, the map `(s, t) ↦ Ψ s t`
is continuous on `[0, 1] × [0, 1]`, and `Ψ 0 = γ₀`, `Ψ 1 = γ₁` on `[0, 1]`. -/
structure IsLeafwiseHomotopy (Ψ : ℝ → ℝ → M) (γ₀ γ₁ : ℝ → M) : Prop where
  /-- A leafwise homotopy is jointly continuous on the unit square. -/
  continuousOn_uncurry : ContinuousOn (Function.uncurry Ψ) (Icc 0 1 ×ˢ Icc 0 1)
  /-- The paths of a leafwise homotopy are leafwise. -/
  isLeafwisePath : ∀ s ∈ Icc (0 : ℝ) 1, F.IsLeafwisePath (Ψ s)
  /-- The paths of a leafwise homotopy start where `γ₀` starts. -/
  apply_zero : ∀ s ∈ Icc (0 : ℝ) 1, Ψ s 0 = γ₀ 0
  /-- The paths of a leafwise homotopy end where `γ₀` ends. -/
  apply_one : ∀ s ∈ Icc (0 : ℝ) 1, Ψ s 1 = γ₀ 1
  /-- A leafwise homotopy from `γ₀` starts with `γ₀`. -/
  eqOn_zero : EqOn (Ψ 0) γ₀ (Icc 0 1)
  /-- A leafwise homotopy to `γ₁` ends with `γ₁`. -/
  eqOn_one : EqOn (Ψ 1) γ₁ (Icc 0 1)

variable {Ψ : ℝ → ℝ → M} {γ γ₀ γ₁ : ℝ → M}

/-- The constant homotopy of a leafwise path is a leafwise homotopy from the path to itself. -/
theorem IsLeafwiseHomotopy.refl (hγ : F.IsLeafwisePath γ) :
    F.IsLeafwiseHomotopy (fun _ ↦ γ) γ γ where
  continuousOn_uncurry := hγ.continuousOn.comp continuousOn_snd mapsTo_snd_prod
  isLeafwisePath _ _ := hγ
  apply_zero _ _ := rfl
  apply_one _ _ := rfl
  eqOn_zero := eqOn_refl _ _
  eqOn_one := eqOn_refl _ _

/-- Running a leafwise homotopy backwards gives a leafwise homotopy in the opposite direction. -/
theorem IsLeafwiseHomotopy.symm (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) :
    F.IsLeafwiseHomotopy (fun s ↦ Ψ (1 - s)) γ₁ γ₀ := by
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 - s ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h₀ : γ₁ 0 = γ₀ 0 :=
    (hΨ.eqOn_one (left_mem_Icc.2 zero_le_one)).symm.trans (hΨ.apply_zero 1 h1)
  have h₁ : γ₁ 1 = γ₀ 1 := (hΨ.eqOn_one h1).symm.trans (hΨ.apply_one 1 h1)
  exact
    { continuousOn_uncurry := hΨ.continuousOn_uncurry.comp
        ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
        fun p hp ↦ ⟨hmem hp.1, hp.2⟩
      isLeafwisePath := fun s hs ↦ hΨ.isLeafwisePath _ (hmem hs)
      apply_zero := fun s hs ↦ (hΨ.apply_zero _ (hmem hs)).trans h₀.symm
      apply_one := fun s hs ↦ (hΨ.apply_one _ (hmem hs)).trans h₁.symm
      eqOn_zero := fun t ht ↦ by simpa only [sub_zero] using hΨ.eqOn_one ht
      eqOn_one := fun t ht ↦ by simpa only [sub_self] using hΨ.eqOn_zero ht }

/-- Running two leafwise homotopies one after the other, each at double speed, gives a leafwise
homotopy. -/
theorem IsLeafwiseHomotopy.trans {Ψ' : ℝ → ℝ → M} {γ₂ : ℝ → M}
    (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) (hΨ' : F.IsLeafwiseHomotopy Ψ' γ₁ γ₂) :
    F.IsLeafwiseHomotopy (fun s ↦ if s ≤ 1 / 2 then Ψ (2 * s) else Ψ' (2 * s - 1)) γ₀ γ₂ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s ≤ 1 / 2) : 2 * s ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith⟩
  have hmem' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : 1 / 2 ≤ s) : 2 * s - 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [hs.2]⟩
  have h₀ : γ₁ 0 = γ₀ 0 := (hΨ.eqOn_one h0).symm.trans (hΨ.apply_zero 1 h1)
  have h₁ : γ₁ 1 = γ₀ 1 := (hΨ.eqOn_one h1).symm.trans (hΨ.apply_one 1 h1)
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 ≤ 1 / 2 then Ψ (2 * p.1) p.2 else Ψ' (2 * p.1 - 1) p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.if (fun p hp ↦ ?_) ?_ ?_
    · have hp₁ : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp.2
      rw [show 2 * p.1 = 1 by rw [hp₁]; norm_num, show (1 : ℝ) - 1 = 0 from sub_self 1]
      exact (hΨ.eqOn_one hp.1.2).trans (hΨ'.eqOn_zero hp.1.2).symm
    · rw [closure_le_eq continuous_fst continuous_const]
      exact hΨ.continuousOn_uncurry.comp ((continuousOn_const.mul continuousOn_fst).prodMk
        continuousOn_snd) fun p hp ↦ ⟨hmem hp.1.1 hp.2, hp.1.2⟩
    · have hg : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ' (2 * p.1 - 1) p.2)
          (Icc 0 1 ×ˢ Icc 0 1 ∩ {p | 1 / 2 ≤ p.1}) :=
        hΨ'.continuousOn_uncurry.comp (((continuousOn_const.mul continuousOn_fst).sub
          continuousOn_const).prodMk continuousOn_snd) fun p hp ↦ ⟨hmem' hp.1.1 hp.2, hp.1.2⟩
      refine hg.mono fun p hp ↦ ⟨hp.1, closure_lt_subset_le continuous_const continuous_fst ?_⟩
      simpa only [not_le] using hp.2
  refine
    { continuousOn_uncurry := hcont.congr fun p _ ↦ by
        simp only [Function.uncurry, apply_ite (fun f : ℝ → M ↦ f p.2)]
      isLeafwisePath := fun s hs ↦ ?_
      apply_zero := fun s hs ↦ ?_
      apply_one := fun s hs ↦ ?_
      eqOn_zero := fun t ht ↦ ?_
      eqOn_one := fun t ht ↦ ?_ }
  · split_ifs with h
    exacts [hΨ.isLeafwisePath _ (hmem hs h), hΨ'.isLeafwisePath _ (hmem' hs (not_le.1 h).le)]
  · split_ifs with h
    exacts [hΨ.apply_zero _ (hmem hs h), (hΨ'.apply_zero _ (hmem' hs (not_le.1 h).le)).trans h₀]
  · split_ifs with h
    exacts [hΨ.apply_one _ (hmem hs h), (hΨ'.apply_one _ (hmem' hs (not_le.1 h).le)).trans h₁]
  · rw [ite_eq_left (by norm_num), mul_zero]
    exact hΨ.eqOn_zero ht
  · rw [ite_eq_right (by norm_num), mul_one, show (2 : ℝ) - 1 = 1 by norm_num]
    exact hΨ'.eqOn_one ht

/-- At each time, the paths `Ψ s` and `Ψ s'` of a leafwise homotopy lie in a common member of a
given open cover of `M` once `s'` is close enough to `s`. -/
private theorem IsLeafwiseHomotopy.eventually_forall_exists_mem
    (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) {α : Type*} {W : α → Set M} (hW : ∀ i, IsOpen (W i))
    (hcov : ⋃ i, W i = univ) (s : unitInterval) :
    ∀ᶠ s' : unitInterval in 𝓝 s, ∀ t : unitInterval, ∃ i, Ψ s t ∈ W i ∧ Ψ s' t ∈ W i := by
  have hcont : Continuous fun p : unitInterval × unitInterval ↦ Ψ p.1 p.2 :=
    hΨ.continuousOn_uncurry.comp_continuous (continuous_subtypeVal.prodMap continuous_subtypeVal)
      fun p ↦ ⟨p.1.property, p.2.property⟩
  -- The tube lemma, over the compact space of times.
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦ ?_).mono
    fun s' hs' t ↦ hs' t (mem_univ t)
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hcov (Ψ s t)
  have ho := (hW i).mem_nhds hi
  filter_upwards [hcont.continuousAt.preimage_mem_nhds ho,
    (hcont.comp (continuous_const.prodMk continuous_snd) :
      Continuous fun p : unitInterval × unitInterval ↦ Ψ s p.2).continuousAt.preimage_mem_nhds
      ho] with p hp hp'
  exact ⟨i, hp', hp⟩

end IsLeafwiseHomotopy

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N₀ N₁ : Type*} [TopologicalSpace N₀] [TopologicalSpace N₁] [ChartedSpace HN N₁]
  {ι₀ : N₀ → M} {ι₁ : N₁ → M} {γ γ' : ℝ → M} {z₀ : N₀} {U V : Set N₀} {Γ Δ : N₀ → ℝ → M}
  {h g : N₀ → N₁}

/-- **Slidings of chartwise close paths have the same germ.** Let `φ` be a good cover of the
foliation, and let `Γ` and `Δ` slide the leafwise paths `γ` and `γ'` from `ι₀` to a transversal
`ι₁`, with endpoint maps `h` and `g`. If `γ` and `γ'` have the same endpoint and, at each time,
lie in a common chart of the cover, then `h` and `g` have the same germ at the base point. -/
theorem IsGoodFoliationCover.germ_eq_of_isSliding [FiniteDimensional ℝ E]
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {m : ℕ∞ω} {α : Type*} {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hc : F.IsGoodFoliationCover φ) (hm : m ≠ 0)
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hs' : F.IsSliding ι₀ ι₁ γ' z₀ V Δ g)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, γ t ∈ (φ i).source ∧ γ' t ∈ (φ i).source)
    (hγ₁ : γ 1 = γ' 1) {m' : ℕ∞ω} (hι : F.IsTransversal J m' ι₁) (hm' : m' ≠ 0) :
    (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  -- In a good cover plaque agreement does not depend on the chart, so the paths need only share
  -- a chart at each time.
  obtain ⟨i, hi, hi'⟩ := hγ 1 (right_mem_Icc.2 zero_le_one)
  refine hs.germ_eq_of_eventually_snd_eq hs' hι hm' (hc.isFoliationChart i) hm hγ₁ hi
    (hs.eventually_snd_eq_one hc.isFoliationChart hm hs' hγ (fun t ht i j hi hi' hj hj' ↦ ?_) hi
      hi')
  have ho := (φ i).open_source.inter (φ j).open_source
  filter_upwards [hs.eventually_apply_mem ⟨t, ht⟩ (ho.mem_nhds ⟨hi, hj⟩),
    hs'.eventually_apply_mem ⟨t, ht⟩ (ho.mem_nhds ⟨hi', hj'⟩)] with z hz₁ hz₂
  exact (hc.snd_eq_iff i j _ hz₁ _ hz₂).1

/-- **Leafwise homotopy invariance of holonomy germs.** On a Hausdorff σ-compact manifold modelled
on a finite-dimensional real space without boundary, let `Γ` and `Δ` slide the leafwise paths `γ`
and `γ'` of a foliation of class at least one from `ι₀` to a transversal `ι₁`, with endpoint maps
`h` and `g`, and let `γ` end at an interior point `ι₁ (h z₀)` of `ι₁`. If `γ` and `γ'` are leafwise
homotopic with fixed ends, then `h` and `g` have the same germ at `z₀`: the holonomy germ of a
leafwise path depends only on its leafwise homotopy class. -/
theorem IsSliding.germ_eq_of_isLeafwiseHomotopy [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold J 1 N₁] {Ψ : ℝ → ℝ → M} (hn : 1 ≤ n)
    (hΨ : F.IsLeafwiseHomotopy Ψ γ γ') (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hs' : F.IsSliding ι₀ ι₁ γ' z₀ V Δ g) (hι : F.IsTransversal J 1 ι₁)
    (hz : J.IsInteriorPoint (h z₀)) :
    (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  have := hι.finiteDimensional one_ne_zero (h z₀)
  obtain ⟨α, -, φ, hc, -⟩ := exists_isGoodFoliationCover F (P := Fin k → ℝ) (Q := G) (m := 1)
    le_rfl (by simpa using hn) (finrank_fin_fun ℝ) (hι.finrank_fin_fun_add_eq one_ne_zero (h z₀))
  -- Every path of the homotopy slides from `ι₀` to `ι₁`.
  have h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z := by
    have hι₀ : ContinuousOn ι₀ U :=
      hs.continuousOn_apply_zero.congr fun z hz ↦ (hs.apply_zero z hz).symm
    filter_upwards [hs.isOpen.mem_nhds hs.mem] with z hz
    exact hι₀.continuousAt (hs.isOpen.mem_nhds hz)
  have hex (s : unitInterval) : ∃ U' Γ' h', F.IsSliding ι₀ ι₁ (Ψ s) z₀ U' Γ' h' := by
    obtain ⟨U', Γ', h', hs'', -⟩ := exists_isSliding hn (hΨ.isLeafwisePath s s.property) h₀
      ((hΨ.apply_zero s s.property).trans hs.path_zero) hι
      ((hΨ.apply_one s s.property).trans hs.path_one) hz
    exact ⟨U', Γ', h', hs''⟩
  -- Paths that agree on `[0, 1]` share a chart of the cover at each time.
  have hcover {γ₁ γ₂ : ℝ → M} (he : EqOn γ₁ γ₂ (Icc 0 1)) :
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, γ₁ t ∈ (φ i).source ∧ γ₂ t ∈ (φ i).source := fun t ht ↦ by
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hc.iUnion_source (γ₁ t)
    exact ⟨i, hi, he ht ▸ hi⟩
  -- The property that some sliding of `Ψ s` has the germ of `h` propagates along the homotopy.
  let B (s : unitInterval) : Prop :=
    ∃ U' Γ' h', F.IsSliding ι₀ ι₁ (Ψ s) z₀ U' Γ' h' ∧ (h' : Germ (𝓝 z₀) N₁) = h
  have hstep {s s' : unitInterval}
      (hss' : ∀ t : unitInterval, ∃ i, Ψ s t ∈ (φ i).source ∧ Ψ s' t ∈ (φ i).source)
      (hB : B s) : B s' := by
    obtain ⟨_, _, h₁, hs₁, hg₁⟩ := hB
    obtain ⟨U₂, Γ₂, h₂, hs₂⟩ := hex s'
    refine ⟨U₂, Γ₂, h₂, hs₂, Eq.trans ?_ hg₁⟩
    refine hc.germ_eq_of_isSliding one_ne_zero hs₂ hs₁ (fun t ht ↦ ?_) ?_ hι one_ne_zero
    · obtain ⟨i, hi, hi'⟩ := hss' ⟨t, ht⟩
      exact ⟨i, hi', hi⟩
    · rw [hΨ.apply_one s' s'.property, hΨ.apply_one s s.property]
  have hloc : IsLocallyConstant B := (IsLocallyConstant.iff_eventually_eq B).2 fun s ↦ by
    filter_upwards [hΨ.eventually_forall_exists_mem (fun i ↦ (φ i).open_source)
      hc.iUnion_source s] with s' hs'
    exact propext ⟨hstep fun t ↦ (hs' t).imp fun _ ↦ And.symm, hstep hs'⟩
  have hB₀ : B 0 := by
    obtain ⟨U₁, Γ₁, h₁, hs₁⟩ := hex 0
    exact ⟨U₁, Γ₁, h₁, hs₁, hc.germ_eq_of_isSliding one_ne_zero hs₁ hs (hcover hΨ.eqOn_zero)
      (hΨ.eqOn_zero (right_mem_Icc.2 zero_le_one)) hι one_ne_zero⟩
  obtain ⟨_, _, h₁, hs₁, hg₁⟩ := hloc.apply_eq_of_preconnectedSpace 0 1 ▸ hB₀
  exact hg₁.symm.trans (hc.germ_eq_of_isSliding one_ne_zero hs₁ hs' (hcover hΨ.eqOn_one)
    (hΨ.eqOn_one (right_mem_Icc.2 zero_le_one)) hι one_ne_zero)

end TauCeti.Foliation
