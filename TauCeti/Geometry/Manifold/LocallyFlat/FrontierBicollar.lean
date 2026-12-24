/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
public import Mathlib.Topology.Connected.Basic

/-!
# Frontier bicollars

A bicollar `b : N × ℝ → M` of a map `f : N → M` presents the image of `f` as the zero slice of a
product, with a positive side and a negative side. This file packages that data for a set `D ⊆ M`
whose frontier contains the image of `f`: `TauCeti.FrontierBicollar M N D` records a map `f` with a
bicollar, its image contained in `frontier D`, its positive side in `interior D` and its negative
side in `Dᶜ`.

The structure records only these side inclusions; it does not assume that `D` is closed or that
the image of `f` is a connected component of `frontier D`. Each lemma below states the additional
hypotheses it needs:

* `TauCeti.FrontierBicollar.preimage_eq`, `TauCeti.FrontierBicollar.apply_mem_iff` and
  `TauCeti.FrontierBicollar.apply_mem_frontier_iff`: for closed `D`, membership in `D` and in its
  frontier along the bicollar is characterized by the depth `p.2`;
* `TauCeti.FrontierBicollar.apply_mem_interior_iff`: membership in `interior D` along the bicollar
  is characterized by positive depth;
* `TauCeti.FrontierBicollar.range_subset_closure_interior`: the image of `f` lies in the closure of
  `interior D`;
* `TauCeti.FrontierBicollar.image_Iio_subset_connectedComponentIn_compl_of_mem_frontier`: for
  closed `D` and preconnected domain `N`, if a point of the image lies in the frontier of a
  complementary component `Z` of `D`, then the whole negative side of the bicollar lies in `Z`;
* `TauCeti.FrontierBicollar.range_subset_frontier_connectedComponentIn_compl_of_mem_frontier`: for
  closed `D` and preconnected domain `N`, if one point of the image lies in `frontier Z`, then the
  whole image lies there.

## Main results

* `TauCeti.FrontierBicollar`: bicollar data for a bicollared subset of `frontier D` with
  prescribed sides.
* `TauCeti.FrontierBicollar.preimage_eq`: `c.b ⁻¹' D = univ ×ˢ Ici 0` for closed `D`.
* `TauCeti.FrontierBicollar.image_Iio_subset_connectedComponentIn_compl_of_mem_frontier`: for
  closed `D` and preconnected domain `N`, the negative side lies in the complementary component
  whose frontier meets the image.
* `TauCeti.FrontierBicollar.range_subset_frontier_connectedComponentIn_compl_of_mem_frontier`: for
  closed `D` and preconnected domain `N`, an image meeting `frontier Z` lies wholly in
  `frontier Z`.
-/

public section

open Set Topology

namespace TauCeti

/-- Bicollar data for a bicollared subset of the frontier of a set `D ⊆ M` with prescribed sides.

The map `f : N → M` is the collared subset and `b` is its bicollar. The image of `f` lies in
`frontier D`, the positive side `b '' (univ ×ˢ Ioi 0)` lies in `interior D`, and the negative side
`b '' (univ ×ˢ Iio 0)` lies in `Dᶜ`. The structure guarantees neither closedness of `D` nor that
`range f` is a connected component of `frontier D`; consumers add such hypotheses where needed. -/
structure FrontierBicollar (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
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
  image_Ioi_subset_interior : b '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ interior D
  /-- The negative side of the bicollar lies in the complement of `D`. -/
  image_Iio_subset_compl : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Dᶜ

namespace FrontierBicollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {D : Set M}

/-- For a closed set `D`, membership in `D` along the bicollar is exactly nonnegative depth:
`c.b ⁻¹' D = univ ×ˢ Ici 0`, so `c.b (y, t) ∈ D ↔ 0 ≤ t`. -/
theorem preimage_eq (c : FrontierBicollar M N D) (hDclosed : IsClosed D) :
    c.b ⁻¹' D = univ ×ˢ Ici (0 : ℝ) := by
  ext ⟨y, t⟩
  simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ici]
  constructor
  · intro h
    by_contra ht
    exact c.image_Iio_subset_compl ⟨(y, t), ⟨mem_univ _, lt_of_not_ge ht⟩, rfl⟩ h
  · intro ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [c.isBicollar.apply_zero]
      exact hDclosed.frontier_subset (c.range_subset_frontier ⟨y, rfl⟩)
    · exact interior_subset (c.image_Ioi_subset_interior ⟨(y, t), ⟨mem_univ _, hpos⟩, rfl⟩)

/-- For a closed set `D`, a point `c.b p` of the bicollar lies in `D` exactly at nonnegative
depth. -/
@[simp]
theorem apply_mem_iff (c : FrontierBicollar M N D) (hD : IsClosed D) {p : N × ℝ} :
    c.b p ∈ D ↔ 0 ≤ p.2 := by
  have h := Set.ext_iff.mp (c.preimage_eq hD) p
  simpa only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ici] using h

/-- A point `c.b p` of the bicollar lies in `interior D` exactly at positive depth. -/
@[simp]
theorem apply_mem_interior_iff (c : FrontierBicollar M N D) {p : N × ℝ} :
    c.b p ∈ interior D ↔ 0 < p.2 := by
  obtain ⟨y, t⟩ := p
  constructor
  · intro h
    by_contra ht
    rcases lt_or_eq_of_le (le_of_not_gt ht) with ht' | rfl
    · exact c.image_Iio_subset_compl ⟨(y, t), ⟨mem_univ _, ht'⟩, rfl⟩ (interior_subset h)
    · have hfr : c.b (y, 0) ∈ frontier D := by
        rw [c.isBicollar.apply_zero]
        exact c.range_subset_frontier ⟨y, rfl⟩
      exact Set.disjoint_left.mp disjoint_interior_frontier h hfr
  · intro ht
    exact c.image_Ioi_subset_interior ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩

/-- For a closed set `D`, a point `c.b p` of the bicollar lies in `frontier D` exactly at depth
zero. -/
@[simp]
theorem apply_mem_frontier_iff (c : FrontierBicollar M N D) (hD : IsClosed D) {p : N × ℝ} :
    c.b p ∈ frontier D ↔ p.2 = 0 := by
  obtain ⟨y, t⟩ := p
  constructor
  · intro h
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact absurd (hD.frontier_subset h)
        (c.image_Iio_subset_compl ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩)
    · exact ht
    · exact absurd h (Set.disjoint_left.mp disjoint_interior_frontier
        (c.image_Ioi_subset_interior ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩))
  · intro ht
    have ht' : t = 0 := ht
    subst ht'
    rw [c.isBicollar.apply_zero]
    exact c.range_subset_frontier ⟨y, rfl⟩

/-- The image of the collared hypersurface lies in the closure of the interior of `D`. -/
theorem range_subset_closure_interior (c : FrontierBicollar M N D) :
    range c.f ⊆ closure (interior D) := by
  rintro _ ⟨y, rfl⟩
  refine closure_mono c.image_Ioi_subset_interior
    (c.isBicollar.apply_mem_closure_image (s := Ioi (0 : ℝ)) ?_ y)
  simp

/-- If a point `f y` of a frontier bicollar lies in the frontier of a complementary component `Z`
of a closed set `D`, then the whole negative side of the bicollar lies in `Z`. The domain `N` is
assumed preconnected so that the negative side is preconnected. -/
theorem image_Iio_subset_connectedComponentIn_compl_of_mem_frontier [PreconnectedSpace N]
    (c : FrontierBicollar M N D) (hDclosed : IsClosed D) {z₀ : M} {y : N}
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ connectedComponentIn Dᶜ z₀ := by
  set Z := connectedComponentIn Dᶜ z₀
  -- Since `f y ∈ closure Z`, the open collar `range b` around `f y` meets `Z`.
  have hVopen : IsOpen (range c.b) := by
    simpa [image_univ] using c.isBicollar.isOpenEmbedding.isOpenMap univ isOpen_univ
  have hmem : c.f y ∈ range c.b := c.isBicollar.range_subset_range ⟨y, rfl⟩
  obtain ⟨z, hzV, hzZ⟩ := mem_closure_iff.mp hy.1 (range c.b) hVopen hmem
  obtain ⟨⟨y', t⟩, rfl⟩ := hzV
  -- `z ∈ Z ⊆ Dᶜ` lies off the collared image, hence at negative depth.
  have hzDc : c.b (y', t) ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hzZ
  have htneg : t < 0 := by
    by_contra ht
    exact hzDc ((c.apply_mem_iff hDclosed).mpr (le_of_not_gt ht))
  have hz_neg : c.b (y', t) ∈ c.b '' (univ ×ˢ Iio (0 : ℝ)) :=
    ⟨(y', t), ⟨mem_univ _, htneg⟩, rfl⟩
  -- The whole negative side is preconnected and lies in `Dᶜ`, so it is trapped in `Z`.
  have hneg_pre : IsPreconnected (c.b '' (univ ×ˢ Iio (0 : ℝ))) :=
    (isPreconnected_univ.prod isPreconnected_Iio).image c.b
      c.isBicollar.isOpenEmbedding.continuous.continuousOn
  have hnegZ : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z := by
    have h := hneg_pre.subset_connectedComponentIn hz_neg c.image_Iio_subset_compl
    rwa [← connectedComponentIn_eq hzZ] at h
  simpa [Z] using hnegZ

/-- If one point of a frontier bicollar lies in the frontier of a complementary component `Z`,
then, for closed `D` and preconnected domain `N`, the whole image lies in `frontier Z`. -/
theorem range_subset_frontier_connectedComponentIn_compl_of_mem_frontier [PreconnectedSpace N]
    (c : FrontierBicollar M N D) (hDclosed : IsClosed D) {z₀ : M} {y : N}
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    range c.f ⊆ frontier (connectedComponentIn Dᶜ z₀) := by
  set Z := connectedComponentIn Dᶜ z₀
  intro p hp
  obtain ⟨y', rfl⟩ := hp
  have hpD : c.f y' ∈ D := hDclosed.frontier_subset (c.range_subset_frontier ⟨y', rfl⟩)
  have hpnotZ : c.f y' ∉ Z := fun hpZ => connectedComponentIn_subset Dᶜ z₀ hpZ hpD
  have hpcl : c.f y' ∈ closure Z := by
    have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by simp
    exact closure_mono (c.image_Iio_subset_connectedComponentIn_compl_of_mem_frontier hDclosed hy)
      (c.isBicollar.apply_mem_closure_image (s := Iio (0 : ℝ)) h0 y')
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hpcl, subset_closure hpnotZ⟩

end FrontierBicollar

end TauCeti
