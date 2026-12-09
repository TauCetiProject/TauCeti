/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Germ.Basic
public import TauCeti.Geometry.Manifold.Foliation.Chart
public import TauCeti.Geometry.Manifold.Foliation.Sliding
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity

/-!
# Uniqueness of holonomy germs

Two slidings of the same leafwise path with a common starting map and an ending transversal
have the same endpoint germ. Near each time, the paths of both slidings stay in a common
foliation chart and their transverse coordinates are constant in time there. Plaque agreement
is independent of the chart used to test it, so connectedness of the time interval propagates
agreement from the starting point to the ending transversal.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2,
  arXiv:math/0504095v2, p. 8.
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

section Transversal

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {ι : N → M}
  {m : ℕ∞} {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}

/-- The transverse coordinate of a foliation chart is injective on a neighbourhood of any point
of a transversal lying in the chart source. -/
theorem IsFoliationChart.exists_mem_nhds_injOn_snd_comp [FiniteDimensional ℝ G]
    (hφ : F.IsFoliationChart φ) (hι : F.IsTransversal J m ι)
    (hm : m ≠ 0) {z : N} (hz : ι z ∈ φ.source) :
    ∃ W ∈ 𝓝 z, InjOn (Prod.snd ∘ φ ∘ ι) W := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hιs : ContMDiffAt J I m ι z := hι.isSmoothEmbedding.contMDiff.contMDiffAt
  have hφs := φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hz)
  have hsd : ContMDiffAt 𝓘(ℝ, P × Q) 𝓘(ℝ, Q) m Prod.snd (φ (ι z)) :=
    (ContinuousLinearMap.snd ℝ P Q).contDiff.contMDiff.contMDiffAt
  refine (hsd.comp z (hφs.comp z hιs)).exists_mem_nhds_injOn hm0 ?_
  have hsnd : mfderiv 𝓘(ℝ, P × Q) 𝓘(ℝ, Q) (Prod.snd : P × Q → Q) (φ (ι z)) =
      ContinuousLinearMap.snd ℝ P Q := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.snd ℝ P Q).fderiv
  rw [mfderiv_comp z (hsd.mdifferentiableAt hm0) (hφs.comp z hιs |>.mdifferentiableAt hm0),
    mfderiv_comp z (hφs.mdifferentiableAt hm0) (hιs.mdifferentiableAt hm0)]
  simp only [Function.comp_apply, hsnd]
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦
    (hι.mfderiv_mem_distribution_iff hm0).1 ?_
  -- If the transverse projection kills the image of a vector, that image is horizontal.
  -- Flattening pulls the horizontal subspace back to the foliation distribution.
  have hmem : (mfderiv I 𝓘(ℝ, P × Q) φ (ι z) (mfderiv J I ι z v) : P × Q) ∈
      LinearMap.ker (LinearMap.snd ℝ P Q) :=
    (LinearMap.mem_ker (f := LinearMap.snd ℝ P Q)).2 hv
  rw [← hφ.map_mfderiv_distribution _ hz] at hmem
  obtain ⟨w, hw, heq⟩ := Submodule.mem_map.1 hmem
  exact (φ.isInvertible_mfderiv hm0 hz).injective heq ▸ hw

end Transversal

section Sliding

variable {N₀ N₁ : Type*} [TopologicalSpace N₀] {ι₀ : N₀ → M} {ι₁ : N₁ → M}
  {γ : ℝ → M} {z₀ : N₀} {U V : Set N₀} {Γ Δ : N₀ → ℝ → M} {h g : N₀ → N₁}

private theorem IsSliding.eventually_mapsTo_ball
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (t : unitInterval) {W : Set M} (hW : W ∈ 𝓝 (γ t)) :
    ∃ r > 0, ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ MapsTo (Γ z) (Metric.ball (t : ℝ) r ∩ unitInterval) W := by
  have ht : (z₀, (t : ℝ)) ∈ U ×ˢ unitInterval := ⟨hs.mem, t.property⟩
  have he : (Function.uncurry Γ) ⁻¹' W ∈ 𝓝[U ×ˢ unitInterval] (z₀, (t : ℝ)) :=
    (hs.continuousOn_uncurry _ ht) (by simpa only [Function.uncurry_apply_pair, hs.eqOn t.property]
      using hW)
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhdsWithin_prod_iff.1 he
  obtain ⟨C, hC, hCB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hB
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hC
  rw [nhdsWithin_eq_nhds.2 (hs.isOpen.mem_nhds hs.mem)] at hA
  refine ⟨r, hr, ?_⟩
  filter_upwards [hA, hs.isOpen.mem_nhds hs.mem] with z hz hzU
  exact ⟨hzU, fun u hu ↦ mem_preimage.1 (hsub (mk_mem_prod hz (hCB ⟨hball hu.1, hu.2⟩)))⟩

private theorem IsSliding.eventually_apply_mem (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (t : unitInterval) {W : Set M} (hW : W ∈ 𝓝 (γ t)) : ∀ᶠ z in 𝓝 z₀, Γ z t ∈ W := by
  obtain ⟨r, hr, he⟩ := hs.eventually_mapsTo_ball t hW
  exact he.mono fun z hz ↦ hz.2 ⟨Metric.mem_ball_self hr, t.property⟩

private theorem IsSliding.eventually_snd_eq (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) 1}
    (hφ : F.IsFoliationChart φ) {t : unitInterval} (ht : γ t ∈ φ.source) :
    ∀ᶠ s : unitInterval in 𝓝 t, ∀ᶠ z in 𝓝 z₀, (φ (Γ z s)).2 = (φ (Γ z t)).2 := by
  obtain ⟨r, hr, he⟩ := hs.eventually_mapsTo_ball t (φ.open_source.mem_nhds ht)
  filter_upwards [continuous_subtypeVal.continuousAt (Metric.ball_mem_nhds (t : ℝ) hr)]
    with s hsball
  have hsball' : (s : ℝ) ∈ Metric.ball (t : ℝ) r := hsball
  have hsub : uIcc (s : ℝ) t ⊆ unitInterval := uIcc_subset_Icc s.property t.property
  have hball : uIcc (s : ℝ) t ⊆ Metric.ball (t : ℝ) r :=
    (convex_ball (t : ℝ) r).ordConnected.uIcc_subset hsball' (Metric.mem_ball_self hr)
  filter_upwards [he] with z hz
  have hsrc := hz.2.mono_left (subset_inter hball hsub)
  obtain hst | hts := le_total (s : ℝ) t
  · rw [uIcc_of_le hst] at hsub hsrc
    exact hφ.snd_eq_of_isLeafwisePath one_ne_zero (hs.isLeafwisePath z hz.1) hsub hsrc hst
  · rw [uIcc_comm, uIcc_of_le hts] at hsub hsrc
    exact (hφ.snd_eq_of_isLeafwisePath one_ne_zero (hs.isLeafwisePath z hz.1) hsub hsrc hts).symm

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
    filter_upwards [hs.eventually_snd_eq hψ ht, hs'.eventually_snd_eq hψ ht,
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

/-- Two slidings of the same leafwise path to a transversal have the same holonomy germ at the
starting point. The starting map can be arbitrary because the slidings start at the same point
for each parameter. -/
theorem IsSliding.germ_eq_of_isSliding (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hs' : F.IsSliding ι₀ ι₁ γ z₀ V Δ g) (hn : 1 ≤ n) (hι : F.IsTransversal J 1 ι₁) :
    (h : Germ (𝓝 z₀) N₁) = (g : Germ (𝓝 z₀) N₁) := by
  apply Filter.Germ.coe_eq.2
  let : FiniteDimensional ℝ G :=
    FiniteDimensional.of_injective (mfderiv J I ι₁ (h z₀)).toLinearMap
      (hι.mfderiv_injective one_ne_zero _)
  have hP : finrank ℝ (Fin k → ℝ) = k := finrank_fin_fun ℝ
  have hPQ : finrank ℝ (Fin k → ℝ) + finrank ℝ G = finrank ℝ E := by
    rw [hP, add_comm]
    exact hι.finrank_add_eq one_ne_zero (h z₀)
  obtain ⟨φ, _, hφ, hφ₁, _, _⟩ := F.exists_isFoliationChart (m := 1) le_rfl
    (by simpa using hn) hP hPQ (γ 1)
  have hbase : h z₀ = g z₀ := hι.injective (hs.path_one.symm.trans hs'.path_one)
  obtain ⟨W, hW, hinj⟩ := hφ.exists_mem_nhds_injOn_snd_comp hι one_ne_zero
    (hs.path_one ▸ hφ₁)
  have hhs := (hs.continuousOn hι.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
    (hs.isOpen.mem_nhds hs.mem)
  have hhs' := (hs'.continuousOn hι.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
    (hs'.isOpen.mem_nhds hs'.mem)
  filter_upwards [hs.eventually_snd_eq_one hn hP hPQ hs' hφ hφ₁,
    hhs hW, hhs' (hbase ▸ hW),
    hs.isOpen.mem_nhds hs.mem, hs'.isOpen.mem_nhds hs'.mem] with z he hh hg hz hz'
  apply hinj hh hg
  simpa only [Function.comp_apply, hs.apply_one z hz, hs'.apply_one z hz'] using he

end Sliding

end TauCeti.Foliation
