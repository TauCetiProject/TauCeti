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
bicollar, its positive side in `interior D` and its negative side in `Dᶜ`; its image then lies in
`frontier D` by `TauCeti.FrontierBicollar.range_subset_frontier`.

The structure records only these side inclusions and the bicollar witness; it does not assume that
`D` is closed or that the image of `f` is a connected component of `frontier D`. Each lemma below
states the additional hypotheses it needs:

* `TauCeti.FrontierBicollar.range_subset_frontier`: the image of `f` lies in `frontier D`;
* `TauCeti.FrontierBicollar.preimage_eq` and `TauCeti.FrontierBicollar.apply_mem_iff`: for closed
  `D`, membership in `D` along the bicollar is characterized by nonnegative depth `p.2`;
* `TauCeti.FrontierBicollar.apply_mem_frontier_iff`: membership in `frontier D` along the bicollar
  is characterized by zero depth, without assuming `D` is closed;
* `TauCeti.FrontierBicollar.apply_zero`: the zero slice of the bicollar is `f`;
  `TauCeti.FrontierBicollar.apply_zero_mem_frontier`,
  `TauCeti.FrontierBicollar.apply_zero_not_mem_interior` and, for closed `D`,
  `TauCeti.FrontierBicollar.apply_zero_mem_of_isClosed`: the corresponding membership statements
  for the zero slice; and `TauCeti.FrontierBicollar.ext`: the structure is determined by its
  bicollar `b`;
* `TauCeti.FrontierBicollar.apply_mem_interior_iff`: membership in `interior D` along the bicollar
  is characterized by positive depth;
* `TauCeti.FrontierBicollar.range_subset_closure_interior`: the image of `f` lies in the closure of
  `interior D`;
* `TauCeti.FrontierBicollar.image_Iio_subset_connectedComponentIn_compl_of_mem_frontier`: for
  preconnected domain `N`, if a point of the image lies in the frontier of a complementary component
  `Z` of `D`, then the whole negative side of the bicollar lies in `Z`;
* `TauCeti.FrontierBicollar.range_subset_frontier_connectedComponentIn_compl_of_mem_frontier`: for
  preconnected domain `N`, if one point of the image lies in `frontier Z`, then the whole image lies
  there.

## Main results

* `TauCeti.FrontierBicollar`: bicollar data for a bicollared subset of `frontier D` with
  prescribed sides.
* `TauCeti.FrontierBicollar.range_subset_frontier`: the image of the collared map lies in
  `frontier D`.
* `TauCeti.FrontierBicollar.preimage_eq`: `c.b ⁻¹' D = univ ×ˢ Ici 0` for closed `D`.
* `TauCeti.FrontierBicollar.apply_zero` and `TauCeti.FrontierBicollar.ext`: the zero slice of the
  bicollar is the collared map, and the bicollar `b` determines the structure.
* `TauCeti.FrontierBicollar.image_Iio_subset_connectedComponentIn_compl_of_mem_frontier`: for
  preconnected domain `N`, the negative side lies in the complementary component whose frontier
  meets the image.
* `TauCeti.FrontierBicollar.range_subset_frontier_connectedComponentIn_compl_of_mem_frontier`: for
  preconnected domain `N`, an image meeting `frontier Z` lies wholly in `frontier Z`.
-/

public section

open Set Topology

namespace TauCeti

/-- Bicollar data for a bicollared subset of the frontier of a set `D ⊆ M` with prescribed sides.

The map `f : N → M` is the collared subset and `b` is its bicollar. The positive side
`b '' (univ ×ˢ Ioi 0)` lies in `interior D` and the negative side `b '' (univ ×ˢ Iio 0)` lies in
`Dᶜ`; the image of `f` lies in `frontier D` by `TauCeti.FrontierBicollar.range_subset_frontier`.
The structure guarantees neither closedness of `D` nor that `range f` is a connected component of
`frontier D`; consumers add such hypotheses where needed. -/
structure FrontierBicollar (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    (D : Set M) where
  /-- The collared hypersurface map. -/
  f : N → M
  /-- The bicollar map. -/
  b : N × ℝ → M
  /-- The bicollar witness. -/
  isBicollar : IsBicollar f b
  /-- The positive side of the bicollar lies in the interior of `D`. -/
  image_Ioi_subset_interior : b '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ interior D
  /-- The negative side of the bicollar lies in the complement of `D`. -/
  image_Iio_subset_compl : b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Dᶜ

namespace FrontierBicollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {D : Set M}

/-- The zero slice of the bicollar is the collared map. -/
@[simp]
theorem apply_zero (c : FrontierBicollar M N D) (y : N) : c.b (y, 0) = c.f y :=
  c.isBicollar.apply_zero y

/-! ### Zero-slice and frontier membership -/

/-- The image of the collared map lies in the frontier of `D`. -/
theorem range_subset_frontier (c : FrontierBicollar M N D) : range c.f ⊆ frontier D := by
  rintro _ ⟨y, rfl⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨?_, ?_⟩
  · exact closure_mono (c.image_Ioi_subset_interior.trans interior_subset)
      (c.isBicollar.apply_mem_closure_image (s := Ioi (0 : ℝ)) (by simp) y)
  · exact closure_mono c.image_Iio_subset_compl
      (c.isBicollar.apply_mem_closure_image (s := Iio (0 : ℝ)) (by simp) y)

/-- The collared map takes values in `frontier D`. -/
@[simp]
theorem apply_zero_mem_frontier (c : FrontierBicollar M N D) (y : N) : c.f y ∈ frontier D :=
  c.range_subset_frontier ⟨y, rfl⟩

/-- The collared map never takes values in `interior D`. -/
@[simp]
theorem apply_zero_not_mem_interior (c : FrontierBicollar M N D) (y : N) : c.f y ∉ interior D :=
  fun h => Set.disjoint_left.mp disjoint_interior_frontier h (c.apply_zero_mem_frontier y)

/-- For closed `D`, the collared map takes values in `D`. -/
@[simp]
theorem apply_zero_mem_of_isClosed (c : FrontierBicollar M N D) (hD : IsClosed D) (y : N) :
    c.f y ∈ D :=
  hD.frontier_subset (c.apply_zero_mem_frontier y)

/-- A frontier bicollar is determined by its bicollar map, since the collared map is its zero
slice. -/
@[ext]
theorem ext {c c' : FrontierBicollar M N D} (h : c.b = c'.b) : c = c' := by
  have hf : c.f = c'.f := funext fun y => by
    rw [← c.apply_zero y, ← c'.apply_zero y, h]
  cases c
  cases c'
  simp_all

/-- For a closed set `D`, membership in `D` along the bicollar is exactly nonnegative depth:
`c.b ⁻¹' D = univ ×ˢ Ici 0`, so `c.b (y, t) ∈ D ↔ 0 ≤ t`. -/
@[simp]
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
    · rw [c.apply_zero]
      exact hDclosed.frontier_subset (c.apply_zero_mem_frontier y)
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
    · exact Set.disjoint_left.mp disjoint_interior_frontier h (by simp)
  · intro ht
    exact c.image_Ioi_subset_interior ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩

/-- A point `c.b p` of the bicollar lies in `frontier D` exactly at depth zero. -/
@[simp]
theorem apply_mem_frontier_iff (c : FrontierBicollar M N D) {p : N × ℝ} :
    c.b p ∈ frontier D ↔ p.2 = 0 := by
  obtain ⟨y, t⟩ := p
  constructor
  · intro h
    rcases lt_trichotomy t 0 with ht | ht | ht
    · -- Negative depth lies in the open negative side, hence in `interior Dᶜ`.
      have hmem : c.b (y, t) ∈ interior Dᶜ :=
        interior_maximal c.image_Iio_subset_compl
          (c.isBicollar.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
          ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩
      have hnot : c.b (y, t) ∉ frontier D := by
        rw [← frontier_compl (s := D)]
        exact Set.disjoint_left.mp disjoint_interior_frontier hmem
      exact absurd h hnot
    · exact ht
    · -- Positive depth lies in the open positive side, hence in `interior D`.
      exact absurd h (Set.disjoint_left.mp disjoint_interior_frontier
        (c.image_Ioi_subset_interior ⟨(y, t), ⟨mem_univ _, ht⟩, rfl⟩))
  · rintro rfl
    simp

/-- The image of the collared hypersurface lies in the closure of the interior of `D`. -/
theorem range_subset_closure_interior (c : FrontierBicollar M N D) :
    range c.f ⊆ closure (interior D) := by
  rintro _ ⟨y, rfl⟩
  refine closure_mono c.image_Ioi_subset_interior
    (c.isBicollar.apply_mem_closure_image (s := Ioi (0 : ℝ)) ?_ y)
  simp

/-- If a point `f y` of a frontier bicollar lies in the frontier of a complementary component `Z`
of `D`, then the whole negative side of the bicollar lies in `Z`. The domain `N` is assumed
preconnected so that the negative side is preconnected. -/
theorem image_Iio_subset_connectedComponentIn_compl_of_mem_frontier [PreconnectedSpace N]
    (c : FrontierBicollar M N D) {z₀ : M} {y : N}
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ connectedComponentIn Dᶜ z₀ := by
  set Z := connectedComponentIn Dᶜ z₀
  -- Since `f y ∈ closure Z`, the open collar `range b` around `f y` meets `Z`.
  have hmem : c.f y ∈ range c.b := c.isBicollar.range_subset_range ⟨y, rfl⟩
  obtain ⟨z, hzV, hzZ⟩ :=
    mem_closure_iff.mp hy.1 (range c.b) c.isBicollar.isOpenEmbedding.isOpen_range hmem
  obtain ⟨⟨y', t⟩, rfl⟩ := hzV
  -- `z ∈ Z ⊆ Dᶜ`.
  have hzDc : c.b (y', t) ∈ Dᶜ := connectedComponentIn_subset Dᶜ z₀ hzZ
  -- The whole negative side is preconnected and lies in `Dᶜ`.
  have hneg_pre : IsPreconnected (c.b '' (univ ×ˢ Iio (0 : ℝ))) :=
    (isPreconnected_univ.prod isPreconnected_Iio).image c.b
      c.isBicollar.isOpenEmbedding.continuous.continuousOn
  -- Some point of the negative side at the fibre over `y'` lies in `Z`.
  have hmemZ : ∃ s : ℝ, s < 0 ∧ c.b (y', s) ∈ Z := by
    by_cases ht : t < 0
    · exact ⟨t, ht, hzZ⟩
    · have ht0 : t = 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt ht) with ht' | ht'
        · exact absurd (interior_subset
            (c.image_Ioi_subset_interior ⟨(y', t), ⟨mem_univ _, ht'⟩, rfl⟩)) hzDc
        · exact ht'.symm
      -- At depth zero the fibre point is `f y' ∈ Z ⊆ Dᶜ`. Since `f y'` lies in the closure of the
      -- negative side, inserting it keeps that side preconnected, and the inserted side lies in
      -- the component `Z` through `f y'`.
      have h0Z : c.f y' ∈ connectedComponentIn Dᶜ z₀ := by
        simpa [Z, ht0] using hzZ
      have hins_pre : IsPreconnected (insert (c.f y') (c.b '' (univ ×ˢ Iio (0 : ℝ)))) :=
        hneg_pre.subset_closure (subset_insert _ _)
          (insert_subset (c.isBicollar.apply_mem_closure_image (s := Iio (0 : ℝ)) (by simp) y')
            subset_closure)
      have hins_sub : insert (c.f y') (c.b '' (univ ×ˢ Iio (0 : ℝ))) ⊆
          connectedComponentIn Dᶜ z₀ := by
        have h := hins_pre.subset_connectedComponentIn (mem_insert_iff.mpr (Or.inl rfl))
          (insert_subset (connectedComponentIn_subset Dᶜ z₀ h0Z) c.image_Iio_subset_compl)
        rwa [← connectedComponentIn_eq h0Z] at h
      exact ⟨-1, by norm_num, hins_sub (Or.inr ⟨(y', (-1 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)⟩
  obtain ⟨s, hsneg, hsbZ⟩ := hmemZ
  have hz_neg : c.b (y', s) ∈ c.b '' (univ ×ˢ Iio (0 : ℝ)) :=
    ⟨(y', s), ⟨mem_univ _, hsneg⟩, rfl⟩
  -- Since the negative side meets `Z` and lies in `Dᶜ`, it is trapped in `Z`.
  have hnegZ : c.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ Z := by
    have h := hneg_pre.subset_connectedComponentIn hz_neg c.image_Iio_subset_compl
    rwa [← connectedComponentIn_eq hsbZ] at h
  simpa [Z] using hnegZ

/-- If one point of a frontier bicollar lies in the frontier of a complementary component `Z`,
then, for preconnected domain `N`, the whole image lies in `frontier Z`. -/
theorem range_subset_frontier_connectedComponentIn_compl_of_mem_frontier [PreconnectedSpace N]
    (c : FrontierBicollar M N D) {z₀ : M} {y : N}
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    range c.f ⊆ frontier (connectedComponentIn Dᶜ z₀) := by
  set Z := connectedComponentIn Dᶜ z₀
  intro p hp
  obtain ⟨y', rfl⟩ := hp
  have hpcl : c.f y' ∈ closure Z := by
    have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by simp
    exact closure_mono (c.image_Iio_subset_connectedComponentIn_compl_of_mem_frontier hy)
      (c.isBicollar.apply_mem_closure_image (s := Iio (0 : ℝ)) h0 y')
  have hpcomp : c.f y' ∈ closure Zᶜ :=
    closure_mono (subset_compl_comm.mpr (connectedComponentIn_subset Dᶜ z₀))
      (frontier_subset_closure (c.apply_zero_mem_frontier y'))
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hpcl, hpcomp⟩

end FrontierBicollar

end TauCeti
