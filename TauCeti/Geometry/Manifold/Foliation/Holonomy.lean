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
agreement from the starting point to the ending transversal.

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
private theorem IsSliding.eventually_snd_eq_one [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hn : 1 ≤ n) (hP : finrank ℝ P = k)
    (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E)
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hs' : F.IsSliding ι₀ ι₁ γ z₀ V Δ g)
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) 1}
    (hφ : F.IsFoliationChart φ) (hφ₁ : γ 1 ∈ φ.source) :
    ∀ᶠ z in 𝓝 z₀, (φ (Γ z 1)).2 = (φ (Δ z 1)).2 := by
  let A (t : unitInterval) : Prop :=
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) 1,
      F.IsFoliationChart ψ ∧ γ t ∈ ψ.source ∧
        ∀ᶠ z in 𝓝 z₀, (ψ (Γ z t)).2 = (ψ (Δ z t)).2
  have htest (t : unitInterval)
      {ψ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) 1}
      (hψ : F.IsFoliationChart ψ) (ht : γ t ∈ ψ.source) :
      A t ↔ ∀ᶠ z in 𝓝 z₀, (ψ (Γ z t)).2 = (ψ (Δ z t)).2 := by
    refine ⟨?_, fun he ↦ ⟨ψ, hψ, ht, he⟩⟩
    rintro ⟨ψ', hψ', ht', he⟩
    obtain ⟨W, hW, hWiff⟩ := hψ'.exists_mem_nhds_snd_eq_iff hψ le_rfl le_rfl ht' ht
    filter_upwards [he, hs.eventually_apply_mem t hW, hs'.eventually_apply_mem t hW]
      with z hz hz₁ hz₂
    exact (hWiff _ hz₁ _ hz₂).1 hz
  have hloc : IsLocallyConstant A := (IsLocallyConstant.iff_eventually_eq A).2 fun t ↦ by
    obtain ⟨ψ, _, hψ, ht, _, _⟩ := F.exists_isFoliationChart (m := 1) le_rfl
      (by simpa using hn) hP hPQ (γ t)
    have hγ : Continuous (fun u : unitInterval ↦ γ u) :=
      continuousOn_iff_continuous_domRestrict.1 hs.isLeafwisePath_path.continuousOn
    filter_upwards [hs.eventually_snd_eq hψ one_ne_zero ht, hs'.eventually_snd_eq hψ one_ne_zero ht,
      hγ.continuousAt (ψ.open_source.mem_nhds ht)] with s h₁ h₂ hsψ
    rw [eq_iff_iff, htest s hψ hsψ, htest t hψ ht]
    constructor <;> intro he <;> filter_upwards [he, h₁, h₂] with z hz hz₁ hz₂
    · exact hz₁.symm.trans (hz.trans hz₂)
    · exact hz₁.trans (hz.trans hz₂.symm)
  have hzero : A 0 := by
    obtain ⟨ψ, _, hψ, ht, _, _⟩ := F.exists_isFoliationChart (m := 1) le_rfl
      (by simpa using hn) hP hPQ (γ 0)
    refine (htest 0 hψ ht).2 ?_
    filter_upwards [hs.isOpen.mem_nhds hs.mem, hs'.isOpen.mem_nhds hs'.mem] with z hz hz'
    rw [Set.Icc.coe_zero, hs.apply_zero z hz, hs'.apply_zero z hz']
  exact (htest 1 hφ hφ₁).1 (hloc.apply_eq_of_preconnectedSpace 0 1 ▸ hzero)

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
  obtain ⟨φ, _, hφ, hφ₁, _, _⟩ := F.exists_isFoliationChart (m := 1) le_rfl
    (by simpa using hn) hP hPQ (γ 1)
  exact hs.germ_eq_of_eventually_snd_eq hs' hι hm hφ one_ne_zero rfl hφ₁
    (hs.eventually_snd_eq_one hn hP hPQ hs' hφ hφ₁)

end TauCeti.Foliation
