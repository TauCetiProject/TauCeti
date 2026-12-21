/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.AdaptedChart
public import TauCeti.Geometry.Manifold.Foliation.PlaqueChain

/-!
# Regularity of sliding endpoint maps

A sliding is only required to depend continuously on its parameter. Nevertheless, between
transversals its endpoint map is a local diffeomorphism: in transverse coordinates it is a
finite composite of the transitions of a good foliation cover.

`TauCeti.Foliation.IsGoodFoliationCover.exists_partialDiffeomorph_of_isSliding` factors the
endpoint map through the initial transverse projection and a partial diffeomorphism to the
ending transversal. The starting map need not be a transversal. This also gives smoothness
of the endpoint whenever the starting map is smooth.

`TauCeti.Foliation.IsGoodFoliationCover.isLocalDiffeomorphOn_of_isSliding` applies this to
two transversals, at every parameter of the sliding. Thus the germ obtained by sliding along
a leafwise path is the germ of a diffeomorphism between open subsets of the transversals.

The results use a good cover with arbitrary index type; countability and local finiteness
play no further role once the transverse transition maps and the chain formula are available.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008),
  §2.2, arXiv:math/0504095v2, pp. 8–11.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Foliation.IsGoodFoliationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  {m : ℕ∞ω} {α : Type*} {F : Foliation I n M k}
  {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
  (hc : F.IsGoodFoliationCover φ)
  {N₀ : Type*} [TopologicalSpace N₀]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ G₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ m N₁]
  {ι₀ : N₀ → M} {ι₁ : N₁ → M} {γ : ℝ → M} {z₀ : N₀} {U : Set N₀}
  {Γ : N₀ → ℝ → M} {h : N₀ → N₁}

include hc

/-- Near the base parameter of a sliding to a transversal, the endpoint map factors through
the transverse projection of any initial chart and a partial diffeomorphism to the ending
transversal. No smoothness of the starting map or of the sliding in its parameter is assumed. -/
theorem exists_partialDiffeomorph_of_isSliding (hm : 1 ≤ m)
    (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h) (hι₁ : F.IsTransversal J₁ m ι₁)
    (hJ₁ : J₁.IsInteriorPoint (h z₀)) {i : α} (hi : ι₀ z₀ ∈ (φ i).source) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, Q) J₁ Q N₁ m,
      (φ i (ι₀ z₀)).2 ∈ Ψ.source ∧
        h =ᶠ[𝓝 z₀] fun z ↦ Ψ (φ i (ι₀ z)).2 := by
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι₁ (h z₀))
  obtain ⟨l, hl⟩ := hc.exists_transitionChain_of_isSliding
    (zero_lt_one.trans_le hm).ne' hs hi hj
  have hf := (hc.isFoliationChart j).isLocalDiffeomorphAt_snd_comp hι₁ hm hj hJ₁
  let Ψ := (hc.transitionChain i j l).trans hf.localInverse
  have hb := hl.self_of_nhds
  have hh := (hs.continuousOn hι₁.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
    (hs.isOpen.mem_nhds hs.mem)
  refine ⟨Ψ, ?_, ?_⟩
  · simp only [Ψ, PartialDiffeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨hb.1, hb.2 ▸ hf.localInverse_mem_source⟩
  · filter_upwards [hl, hh (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)]
      with z hz hz'
    simp only [Ψ, PartialDiffeomorph.coe_trans, Function.comp_apply, hz.2]
    exact (hf.localInverse_left_inv hz').symm

variable {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ G₀ H₀}
  [ChartedSpace H₀ N₀]

/-- The endpoint map of a sliding to a transversal is as smooth at the base parameter as
the starting map, up to the regularity of the good cover and the ending transversal. -/
theorem contMDiffAt_of_isSliding (hm : 1 ≤ m) (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hι₀ : ContMDiffAt J₀ I m ι₀ z₀) (hι₁ : F.IsTransversal J₁ m ι₁)
    (hJ₁ : J₁.IsInteriorPoint (h z₀)) : ContMDiffAt J₀ J₁ m h z₀ := by
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι₀ z₀)
  obtain ⟨Ψ, hΨ, he⟩ := hc.exists_partialDiffeomorph_of_isSliding hm hs hι₁ hJ₁ hi
  have hπ := contDiff_snd.contMDiff.contMDiffAt.comp z₀
    (((φ i).contMDiffOn.contMDiffAt ((φ i).open_source.mem_nhds hi)).comp z₀ hι₀)
  have hcomp := (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hΨ)).comp z₀ hπ
  exact hcomp.congr_of_eventuallyEq he

/-- A sliding between transversals has a local diffeomorphism as its endpoint map at the
base parameter, provided both transversal points are interior points. -/
theorem isLocalDiffeomorphAt_of_isSliding [CompleteSpace G₀] [IsManifold J₀ m N₀]
    (hm : 1 ≤ m) (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hι₀ : F.IsTransversal J₀ m ι₀) (hι₁ : F.IsTransversal J₁ m ι₁)
    (hJ₀ : J₀.IsInteriorPoint z₀) (hJ₁ : J₁.IsInteriorPoint (h z₀)) :
    IsLocalDiffeomorphAt J₀ J₁ m h z₀ := by
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι₀ z₀)
  obtain ⟨Ψ, hΨ, he⟩ := hc.exists_partialDiffeomorph_of_isSliding hm hs hι₁ hJ₁ hi
  have hπ := (hc.isFoliationChart i).isLocalDiffeomorphAt_snd_comp hι₀ hm hi hJ₀
  exact (hπ.comp (hg := Ψ.isLocalDiffeomorphAt _ _ _ hΨ)).congr_of_eventuallyEq he

/-- On boundaryless transversals, the endpoint map is a local diffeomorphism at every
parameter of the sliding, hence has the regularity of the charts and transversals throughout
the parameter domain. -/
theorem isLocalDiffeomorphOn_of_isSliding [CompleteSpace G₀] [IsManifold J₀ m N₀]
    [BoundarylessManifold J₀ N₀] [BoundarylessManifold J₁ N₁]
    (hm : 1 ≤ m) (hs : F.IsSliding ι₀ ι₁ γ z₀ U Γ h)
    (hι₀ : F.IsTransversal J₀ m ι₀) (hι₁ : F.IsTransversal J₁ m ι₁) :
    IsLocalDiffeomorphOn J₀ J₁ m h U :=
  fun z ↦ hc.isLocalDiffeomorphAt_of_isSliding hm (hs.recenter z.property) hι₀ hι₁
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint

end TauCeti.Foliation.IsGoodFoliationCover
