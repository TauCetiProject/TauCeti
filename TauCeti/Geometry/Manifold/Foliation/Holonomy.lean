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
paths and any family of foliation charts in which plaque agreement does not depend on the chart.

The last step holds for slidings of two different paths with a common endpoint: if, for all
parameters near the base point, their paths end in the same plaque of a foliation chart, then
their endpoint maps have the same germ (`TauCeti.Foliation.IsSliding.germ_eq_of_eventually_snd_eq`).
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
from `ι₀` to `ι₁`, and let `φ` be a family of foliation charts such that, at each time, some chart
contains both `γ t` and `γ' t`, and plaque agreement of the slid points near these two points
does not depend on which such chart tests it. Then, for all parameters near the base point, the
slid paths end in the same plaque of any chart containing both `γ 1` and `γ' 1`. -/
theorem IsSliding.eventually_snd_eq_one {γ' : ℝ → M} {m : ℕ∞ω} {α : Type*}
    {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} (hφ : ∀ i, F.IsFoliationChart (φ i))
    (hm : m ≠ 0) (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hs' : F.IsSliding ι₀ ι₁ γ' z₀ V Δ g)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, γ t ∈ (φ i).source ∧ γ' t ∈ (φ i).source)
    (hiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, γ t ∈ (φ i).source → γ' t ∈ (φ i).source →
      γ t ∈ (φ j).source → γ' t ∈ (φ j).source →
      ∀ᶠ z in 𝓝 z₀, (φ i (Γ z t)).2 = (φ i (Δ z t)).2 → (φ j (Γ z t)).2 = (φ j (Δ z t)).2)
    {i : α} (hi : γ 1 ∈ (φ i).source) (hi' : γ' 1 ∈ (φ i).source) :
    ∀ᶠ z in 𝓝 z₀, (φ i (Γ z 1)).2 = (φ i (Δ z 1)).2 := by
  let A (t : unitInterval) : Prop := ∃ i, γ t ∈ (φ i).source ∧ γ' t ∈ (φ i).source ∧
    ∀ᶠ z in 𝓝 z₀, (φ i (Γ z t)).2 = (φ i (Δ z t)).2
  have htest (t : unitInterval) (i : α) (hi : γ t ∈ (φ i).source)
      (hi' : γ' t ∈ (φ i).source) :
      A t ↔ ∀ᶠ z in 𝓝 z₀, (φ i (Γ z t)).2 = (φ i (Δ z t)).2 := by
    refine ⟨?_, fun he ↦ ⟨i, hi, hi', he⟩⟩
    rintro ⟨j, hj, hj', he⟩
    filter_upwards [he, hiff t t.property j i hj hj' hi hi'] with z hz himp
    exact himp hz
  have hloc : IsLocallyConstant A := (IsLocallyConstant.iff_eventually_eq A).2 fun t ↦ by
    obtain ⟨i, hi, hi'⟩ := hγ t t.property
    have hc₁ : Continuous (fun u : unitInterval ↦ γ u) :=
      continuousOn_iff_continuous_domRestrict.1 hs.isLeafwisePath_path.continuousOn
    have hc₂ : Continuous (fun u : unitInterval ↦ γ' u) :=
      continuousOn_iff_continuous_domRestrict.1 hs'.isLeafwisePath_path.continuousOn
    filter_upwards [hc₁.continuousAt ((φ i).open_source.mem_nhds hi),
      hc₂.continuousAt ((φ i).open_source.mem_nhds hi'),
      hs.eventually_snd_eq (hφ i) hm hi, hs'.eventually_snd_eq (hφ i) hm hi'] with s hsi hsi' h₁ h₂
    rw [eq_iff_iff, htest s i hsi hsi', htest t i hi hi']
    constructor <;> intro he <;> filter_upwards [he, h₁, h₂] with z hz hz₁ hz₂
    · exact hz₁.symm.trans (hz.trans hz₂)
    · exact hz₁.trans (hz.trans hz₂.symm)
  have hzero : A 0 := by
    obtain ⟨i, hi, hi'⟩ := hγ _ (0 : unitInterval).property
    refine (htest 0 i hi hi').2 ?_
    filter_upwards [hs.isOpen.mem_nhds hs.mem, hs'.isOpen.mem_nhds hs'.mem] with z hz hz'
    rw [Set.Icc.coe_zero, hs.apply_zero z hz, hs'.apply_zero z hz']
  exact (htest 1 i hi hi').1 (hloc.apply_eq_of_preconnectedSpace 0 1 ▸ hzero)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  [TopologicalSpace N₁] [ChartedSpace HN N₁]
  [FiniteDimensional ℝ E] [I.Boundaryless]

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
  apply Filter.Germ.coe_eq.2
  have := hι.finiteDimensional hm' (h z₀)
  have hbase : h z₀ = g z₀ := hs.apply_eq_of_injective hι.injective (hγ.trans hs'.path_one)
  obtain ⟨W, hW, hinj⟩ := hφ.exists_mem_nhds_injOn_snd_comp hι hm hm' (hs.path_one ▸ hφ₁)
  have hhs := (hs.continuousOn hι.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
    (hs.isOpen.mem_nhds hs.mem)
  have hhs' := (hs'.continuousOn hι.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
    (hs'.isOpen.mem_nhds hs'.mem)
  filter_upwards [he, hhs hW, hhs' (hbase ▸ hW),
    hs.isOpen.mem_nhds hs.mem, hs'.isOpen.mem_nhds hs'.mem] with z he hh hg hz hz'
  apply hinj hh hg
  simpa only [Function.comp_apply, hs.apply_one z hz, hs'.apply_one z hz'] using he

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
  obtain ⟨φ, hφ₁⟩ := hex (γ 1)
  refine hs.germ_eq_of_eventually_snd_eq hs' hι hm φ.property one_ne_zero rfl hφ₁
    (hs.eventually_snd_eq_one (fun ψ ↦ ψ.property) one_ne_zero hs'
      (fun t _ ↦ (hex (γ t)).imp fun _ ht ↦ ⟨ht, ht⟩) (fun t ht₀ ψ ψ' ht _ ht' _ ↦ ?_) hφ₁ hφ₁)
  obtain ⟨W, hW, hWiff⟩ := ψ.property.exists_mem_nhds_snd_eq_iff ψ'.property le_rfl le_rfl ht ht'
  filter_upwards [hs.eventually_apply_mem ⟨t, ht₀⟩ hW, hs'.eventually_apply_mem ⟨t, ht₀⟩ hW]
    with z hz₁ hz₂
  exact (hWiff _ hz₁ _ hz₂).1

end TauCeti.Foliation
