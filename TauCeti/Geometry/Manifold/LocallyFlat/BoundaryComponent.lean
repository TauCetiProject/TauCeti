/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Boundary components along bicollars

A bicollar `b : N × ℝ → M` of a map `f : N → M` presents the image of `f` as the zero slice of a
product, with a positive side and a negative side. This file packages that data for a set `D ⊆ M`
whose frontier contains the image of `f`: `TauCeti.BoundaryComponentData M N D` records a map `f`
with a bicollar, its image contained in `frontier D`, its positive side in `interior D` and its
negative side in `Dᶜ`.

The structure records only these side inclusions; it does not assume that `D` is closed or that
the image of `f` is a connected component of `frontier D`. Each lemma below states the additional
hypotheses it needs:

* `TauCeti.BoundaryComponentData.preimage_eq`: for closed `D`, the preimage of `D` along the
  bicollar is `univ ×ˢ Ici 0`, so membership in `D` is exactly nonnegative depth;
* `TauCeti.BoundaryComponentData.negative_strip_subset_of_frontier`: if a point of the image lies
  in the frontier of a complementary component `Z` of a closed set `D`, then a full negative strip
  of the bicollar lies in `Z`;
* `TauCeti.BoundaryComponentData.range_subset_frontier_of_mem_frontier`: if the image is
  preconnected and one of its points lies in `frontier Z`, then the whole image lies there.

## Main results

* `TauCeti.BoundaryComponentData`: bicollar data for a bicollared subset of `frontier D` with
  prescribed sides.
* `TauCeti.BoundaryComponentData.preimage_eq`: `c.b ⁻¹' D = univ ×ˢ Ici 0` for closed `D`.
* `TauCeti.BoundaryComponentData.negative_strip_subset_of_frontier`: a negative strip lies in the
  complementary component whose frontier meets the image.
* `TauCeti.BoundaryComponentData.range_subset_frontier_of_mem_frontier`: a preconnected image
  meeting `frontier Z` lies wholly in `frontier Z`.
-/

public section

open Set Topology

namespace TauCeti

/-- Bicollar data for a bicollared subset of the frontier of a set `D ⊆ M` with prescribed sides.

The map `f : N → M` is the collared subset and `b` is its bicollar. The image of `f` lies in
`frontier D`, the positive side `b '' (univ ×ˢ Ioi 0)` lies in `interior D`, and the negative side
`b '' (univ ×ˢ Iio 0)` lies in `Dᶜ`. The structure guarantees neither closedness of `D` nor that
`range f` is a connected component of `frontier D`; consumers add such hypotheses where needed. -/
structure BoundaryComponentData (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    (D : Set M) where
  /-- The collared hypersurface map. -/
  f : N → M
  /-- The bicollar map. -/
  b : N × ℝ → M
  /-- The bicollar witness. -/
  isBicollar : IsBicollar f b
  /-- The collared hypersurface lies in the frontier of `D`. -/
  range_subset_frontier : range f ⊆ frontier D
  /-- The positive side of the bicollar lies in the interior of `D`. -/
  positive_side_subset : b '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ interior D
  /-- The negative side of the bicollar lies in the complement of `D`. -/
  negative_side_subset : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Dᶜ

namespace BoundaryComponentData

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {D : Set M}

/-- For a closed set `D`, membership in `D` along the bicollar of a boundary component is exactly
nonnegative depth: `c.b ⁻¹' D = univ ×ˢ Ici 0`, so `c.b (y, t) ∈ D ↔ 0 ≤ t`. -/
theorem preimage_eq (c : BoundaryComponentData M N D) (hDclosed : IsClosed D) :
    c.b ⁻¹' D = univ ×ˢ Ici (0 : ℝ) := by
  ext ⟨y, t⟩
  simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ici]
  constructor
  · intro h
    by_contra ht
    exact c.negative_side_subset ⟨(y, t), ⟨mem_univ _, lt_of_not_ge ht⟩, rfl⟩ h
  · intro ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [c.isBicollar.apply_zero]
      exact hDclosed.frontier_subset (c.range_subset_frontier ⟨y, rfl⟩)
    · exact interior_subset (c.positive_side_subset ⟨(y, t), ⟨mem_univ _, hpos⟩, rfl⟩)

/-- If a point `f y` of a boundary component lies in the frontier of a complementary component `Z`
of a closed set `D`, then a full negative strip of radius `ρ` around `f y` lies in `Z`. The
domain `N` of the boundary component is assumed preconnected so that the whole negative side is
preconnected; it then lies in the component of any of its points that belongs to `Z`. -/
theorem negative_strip_subset_of_frontier [PreconnectedSpace N] (c : BoundaryComponentData M N D)
    (hDclosed : IsClosed D) {ρ : ℝ} (hρ : 0 < ρ) {Z : Set M} {z₀ : M}
    (hZ : Z = connectedComponentIn Dᶜ z₀) {y : N} (hy : c.f y ∈ frontier Z) :
    c.b '' (univ ×ˢ Ioo (-ρ) 0) ⊆ Z := by
  have hVopen : IsOpen (c.b '' (univ ×ˢ Ioo (-ρ) ρ)) :=
    c.isBicollar.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hpV : c.f y ∈ c.b '' (univ ×ˢ Ioo (-ρ) ρ) := by
    refine ⟨(y, 0), ⟨mem_univ _, ⟨by linarith, hρ⟩⟩, ?_⟩
    exact c.isBicollar.apply_zero y
  -- Since `f y` lies in `closure Z`, the open neighbourhood `range b` of `f y` meets `Z`.
  obtain ⟨z, hzV, hzZ⟩ := mem_closure_iff.mp hy.1 _ hVopen hpV
  obtain ⟨⟨y', t⟩, _, rfl⟩ := hzV
  have hzZ' : c.b (y', t) ∈ connectedComponentIn Dᶜ z₀ := hZ ▸ hzZ
  have hzDc : c.b (y', t) ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hzZ'
  -- The point is off the collared image and has negative depth.
  have hD_iff : c.b (y', t) ∈ D ↔ (0 : ℝ) ≤ t := by
    simpa using Set.ext_iff.mp (c.preimage_eq hDclosed) (y', t)
  have htneg : t < 0 := by
    by_contra ht
    exact hzDc (hD_iff.mpr (le_of_not_gt ht))
  have hz_neg : c.b (y', t) ∈ c.b '' (univ ×ˢ Iio (0 : ℝ)) := by
    have hmem : c.b (y', t) ∈ range c.b \ range c.f := by
      refine ⟨mem_range_self _, fun hf => hzDc ?_⟩
      exact hDclosed.frontier_subset (c.range_subset_frontier hf)
    rw [c.isBicollar.range_diff_range_eq_union] at hmem
    rcases hmem with hpos | hneg
    · obtain ⟨⟨y'', t''⟩, ⟨-, ht''⟩, heq⟩ := hpos
      have htt : t'' = t := (Prod.ext_iff.mp (c.isBicollar.isOpenEmbedding.injective heq)).2
      have ht''pos : (0 : ℝ) < t'' := ht''
      rw [htt] at ht''pos
      linarith
    · exact hneg
  -- The whole negative side is preconnected and lies in `Dᶜ`, so it is trapped in `Z`.
  have hneg_pre : IsPreconnected (c.b '' (univ ×ˢ Iio (0 : ℝ))) :=
    (isPreconnected_univ.prod isPreconnected_Iio).image c.b
      c.isBicollar.isOpenEmbedding.continuous.continuousOn
  have hneg_sub : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Dᶜ := by
    rintro _ ⟨⟨y'', t'⟩, ⟨-, ht'⟩, rfl⟩
    exact c.negative_side_subset ⟨(y'', t'), ⟨mem_univ _, ht'⟩, rfl⟩
  have hnegZ : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z := by
    rw [hZ]
    have h := hneg_pre.subset_connectedComponentIn hz_neg hneg_sub
    rwa [← connectedComponentIn_eq hzZ'] at h
  rintro _ ⟨⟨y'', t'⟩, ⟨hyu, ht'⟩, rfl⟩
  exact hnegZ ⟨(y'', t'), ⟨hyu, ht'.2⟩, rfl⟩

/-- If one point of a boundary component lies in the frontier of a complementary component `Z`,
then, for a closed `D` and preconnected domain `N`, the whole component lies in `frontier Z`. -/
theorem range_subset_frontier_of_mem_frontier [PreconnectedSpace N]
    (c : BoundaryComponentData M N D) (hDclosed : IsClosed D) {z₀ : M} {y : N}
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    range c.f ⊆ frontier (connectedComponentIn Dᶜ z₀) := by
  set Z := connectedComponentIn Dᶜ z₀
  intro p hp
  obtain ⟨y', rfl⟩ := hp
  have hpD : c.f y' ∈ D := by
    have hfmem : c.f y' ∈ frontier D := c.range_subset_frontier ⟨y', rfl⟩
    exact hDclosed.frontier_subset hfmem
  have hpnotZ : c.f y' ∉ Z := fun hpZ => by
    have hpDc : c.f y' ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hpZ
    exact hpDc hpD
  have hpcl : c.f y' ∈ closure Z := by
    have h0 : (0 : ℝ) ∈ closure (Ioo (-1 : ℝ) 0) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
      norm_num
    exact closure_mono (c.negative_strip_subset_of_frontier hDclosed one_pos (Z := Z) rfl hy)
      (c.isBicollar.apply_mem_closure_image (s := Ioo (-1) 0) h0 y')
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hpcl, subset_closure hpnotZ⟩

end BoundaryComponentData

end TauCeti
