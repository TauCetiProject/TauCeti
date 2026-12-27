/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import TauCeti.Geometry.Manifold.Foliation.Sliding.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Uniqueness of holonomy germs

Two slidings of the same leafwise path with a common starting map and an ending transversal
have the same endpoint germ. Near each time, the paths of both slidings stay in a common
foliation chart and their transverse coordinates are constant in time there. Plaque agreement
is independent of the chart used to test it, so connectedness of the time interval propagates
agreement from the starting point to the ending transversal. The propagation step
(`TauCeti.Foliation.IsSliding.eventually_snd_eq_one`) is stated for slidings of two different
paths and a family of foliation charts, each used on an open set of times on which it contains both
paths, such that plaque agreement does not depend on the chart used.

The last step holds for slidings of two different paths with a common endpoint: if, for all
parameters near the base point, their paths end in the same plaque of a foliation chart, then
their endpoint maps have the same germ (`TauCeti.Foliation.IsSliding.germ_eq_of_eventually_snd_eq`).
It rests on `TauCeti.Foliation.IsFoliationChart.germ_eq_of_eventually_snd_eq`: two maps to a
transversal that agree at the base point, are continuous there and stay in the same plaques of a
foliation chart have the same germ.
`TauCeti.Foliation.IsSliding.germ_eq_of_isLeafwiseHomotopy` uses this to show that leafwise
homotopic paths have the same holonomy germ.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2,
  arXiv:math/0504095v2, p. 8.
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
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

variable {N₀ N₁ : Type*} [TopologicalSpace N₀] {ι₀ : N₀ → M} {ι₁ : N₁ → M}
  {γ : ℝ → M} {z₀ : N₀} {U V : Set N₀} {Γ Δ : N₀ → ℝ → M} {h g : N₀ → N₁}

-- The formal proof adapts the argument in Tau Ceti PR #56723:
-- https://github.com/TauCetiProject/TauCeti/pull/56723
/-- **Propagation of plaque agreement.** Let `Γ` and `Δ` slide the leafwise paths `γ` and `γ'`
from `ι₀` to `ι₁`. Let `φ` be a family of foliation charts, and let the open sets `S i` of times
cover `[0, 1]`, such that `φ i` contains both `γ t` and `γ' t` for `t ∈ S i`. Suppose that, at each
time in `S i ∩ S j`, plaque agreement in `φ i` of the slid points implies plaque agreement in `φ j`
for all parameters near the base point. Then, for all parameters near the base point, the slid
paths end in the same plaque of any chart `φ i` with `1 ∈ S i`. -/
theorem IsSliding.eventually_snd_eq_one {γ' : ℝ → M} {m : ℕ∞ω} {α : Type*}
    {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : ∀ i, F.IsFoliationChart (φ i))
    (hm : m ≠ 0) (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hs' : F.IsSliding ι₀ ι₁ γ' z₀ V Δ g)
    {S : α → Set unitInterval} (hS : ∀ i, IsOpen (S i)) (hcov : ⋃ i, S i = univ)
    (hγ : ∀ i, ∀ t ∈ S i, γ t ∈ (φ i).source ∧ γ' t ∈ (φ i).source)
    (hiff : ∀ i j, ∀ t ∈ S i ∩ S j,
      ∀ᶠ z in 𝓝 z₀, (φ i (Γ z t)).2 = (φ i (Δ z t)).2 → (φ j (Γ z t)).2 = (φ j (Δ z t)).2)
    {i : α} (hi : 1 ∈ S i) :
    ∀ᶠ z in 𝓝 z₀, (φ i (Γ z 1)).2 = (φ i (Δ z 1)).2 := by
  let A (t : unitInterval) : Prop := ∃ i, t ∈ S i ∧
    ∀ᶠ z in 𝓝 z₀, (φ i (Γ z t)).2 = (φ i (Δ z t)).2
  have htest (t : unitInterval) (i : α) (hi : t ∈ S i) :
      A t ↔ ∀ᶠ z in 𝓝 z₀, (φ i (Γ z t)).2 = (φ i (Δ z t)).2 := by
    refine ⟨?_, fun he ↦ ⟨i, hi, he⟩⟩
    rintro ⟨j, hj, he⟩
    filter_upwards [he, hiff j i t ⟨hj, hi⟩] with z hz himp
    exact himp hz
  have hloc : IsLocallyConstant A := (IsLocallyConstant.iff_eventually_eq A).2 fun t ↦ by
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hcov t
    filter_upwards [(hS i).mem_nhds hi, hs.eventually_snd_eq (hφ i) hm (hγ i t hi).1,
      hs'.eventually_snd_eq (hφ i) hm (hγ i t hi).2] with s hsi h₁ h₂
    rw [eq_iff_iff, htest s i hsi, htest t i hi]
    constructor <;> intro he <;> filter_upwards [he, h₁, h₂] with z hz hz₁ hz₂
    · exact hz₁.symm.trans (hz.trans hz₂)
    · exact hz₁.trans (hz.trans hz₂.symm)
  have hzero : A 0 := by
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hcov 0
    refine (htest 0 i hi).2 ?_
    filter_upwards [hs.isOpen.mem_nhds hs.mem, hs'.isOpen.mem_nhds hs'.mem] with z hz hz'
    rw [Set.Icc.coe_zero, hs.apply_zero z hz, hs'.apply_zero z hz']
  exact (htest 1 i hi).1 (hloc.apply_eq_of_preconnectedSpace 0 1 ▸ hzero)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  [TopologicalSpace N₁] [ChartedSpace HN N₁]
  [FiniteDimensional ℝ E] [I.Boundaryless]

omit [I.Boundaryless] in
/-- Let `φ` be a foliation chart and `ι₁` a transversal, and let `h g : N₀ → N₁` be continuous at
`z₀` with `h z₀ = g z₀` and `ι₁ (h z₀)` in the chart source. If, for all points near `z₀`,
`ι₁ (h z)` and `ι₁ (g z)` lie in the same plaque of `φ`, then `h` and `g` have the same germ at
`z₀`: the transverse coordinate of `φ` is injective on `ι₁` near `h z₀`. -/
theorem IsFoliationChart.germ_eq_of_eventually_snd_eq {m m' : ℕ∞ω}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : F.IsFoliationChart φ) (hm : m ≠ 0)
    (hι : F.IsTransversal J m' ι₁) (hm' : m' ≠ 0) (hh : ContinuousAt h z₀)
    (hg : ContinuousAt g z₀) (hbase : h z₀ = g z₀) (hφ₁ : ι₁ (h z₀) ∈ φ.source)
    (he : ∀ᶠ z in 𝓝 z₀, (φ (ι₁ (h z))).2 = (φ (ι₁ (g z))).2) :
    (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  have := hι.finiteDimensional hm' (h z₀)
  obtain ⟨W, hW, hinj⟩ := hφ.exists_mem_nhds_injOn_snd_comp hι hm hm' hφ₁
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [he, hh hW, hg (hbase ▸ hW)] with z he hhz hgz
  exact hinj hhz hgz he

omit [I.Boundaryless] in
/-- Let two slidings to a transversal `ι₁` have paths `γ` and `γ'` with the same endpoint, and let
`φ` be a foliation chart around that endpoint. If, for all parameters near the base point, the
paths of the two slidings end in the same plaque of `φ`, then the two endpoint maps have the same
germ at the base point. -/
theorem IsSliding.germ_eq_of_eventually_snd_eq {γ' : ℝ → M} (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hs' : F.IsSliding ι₀ ι₁ γ' z₀ V Δ g) {m m' : ℕ∞ω} (hι : F.IsTransversal J m' ι₁)
    (hm' : m' ≠ 0) {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : m ≠ 0) (hγ : γ 1 = γ' 1) (hφ₁ : γ 1 ∈ φ.source)
    (he : ∀ᶠ z in 𝓝 z₀, (φ (Γ z 1)).2 = (φ (Δ z 1)).2) :
    (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  refine hφ.germ_eq_of_eventually_snd_eq hm hι hm'
    ((hs.continuousOn hι.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
      (hs.isOpen.mem_nhds hs.mem))
    ((hs'.continuousOn hι.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
      (hs'.isOpen.mem_nhds hs'.mem))
    (hs.apply_eq_of_injective hι.injective (hγ.trans hs'.path_one)) (hs.path_one ▸ hφ₁) ?_
  filter_upwards [he, hs.isOpen.mem_nhds hs.mem, hs'.isOpen.mem_nhds hs'.mem] with z he hz hz'
  rwa [← hs.apply_one z hz, ← hs'.apply_one z hz']

/-- Two slidings of the same leafwise path to a transversal have the same holonomy germ at the
starting point. The starting map can be arbitrary because the slidings start at the same point
for each parameter. -/
theorem IsSliding.germ_eq_of_isSliding (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hs' : F.IsSliding ι₀ ι₁ γ z₀ V Δ g) (hn : 1 ≤ n) {m : ℕ∞ω}
    (hι : F.IsTransversal J m ι₁) (hm : m ≠ 0) :
    (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  have := hι.finiteDimensional hm (h z₀)
  have hP : finrank ℝ (Fin k → ℝ) = k := finrank_fin_fun ℝ
  have hPQ := hι.finrank_fin_fun_add_eq hm (h z₀)
  have hex (x : M) : ∃ ψ : {ψ : PartialDiffeomorph I 𝓘(ℝ, (Fin k → ℝ) × G) M _ 1 //
      F.IsFoliationChart ψ}, x ∈ ψ.val.source := by
    obtain ⟨ψ, _, hψ, hx, _, _⟩ := F.exists_isFoliationChart (m := 1) le_rfl
      (by simpa using hn) hP hPQ x
    exact ⟨⟨ψ, hψ⟩, hx⟩
  have hγ : Continuous fun t : unitInterval ↦ γ t :=
    continuousOn_iff_continuous_domRestrict.1 hs.isLeafwisePath_path.continuousOn
  obtain ⟨φ, hφ₁⟩ := hex (γ 1)
  refine hs.germ_eq_of_eventually_snd_eq hs' hι hm φ.property one_ne_zero rfl hφ₁
    (hs.eventually_snd_eq_one (fun ψ ↦ ψ.property) one_ne_zero hs'
      (S := fun ψ ↦ {t | γ t ∈ ψ.val.source}) (fun ψ ↦ ψ.val.open_source.preimage hγ)
      (iUnion_eq_univ_iff.2 fun t ↦ hex (γ t)) (fun _ _ ht ↦ ⟨ht, ht⟩)
      (fun ψ ψ' t ht ↦ ?_) hφ₁)
  obtain ⟨W, hW, hWiff⟩ :=
    ψ.property.exists_mem_nhds_snd_eq_iff ψ'.property le_rfl le_rfl ht.1 ht.2
  filter_upwards [hs.eventually_apply_mem t hW, hs'.eventually_apply_mem t hW] with z hz₁ hz₂
  exact (hWiff _ hz₁ _ hz₂).1

end TauCeti.Foliation
