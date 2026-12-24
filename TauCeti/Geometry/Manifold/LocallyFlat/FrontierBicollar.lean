/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Geometry.Manifold.LocallyFlat.Separation
import TauCeti.Topology.ConnectedComponents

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
  `TauCeti.FrontierBicollar.f_mem_frontier`,
  `TauCeti.FrontierBicollar.f_notMem_interior` and, for closed `D`,
  `TauCeti.FrontierBicollar.f_mem_of_isClosed`: the corresponding membership statements for the
  collared map `f`; and `TauCeti.FrontierBicollar.ext`: the structure is determined by its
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

The file also proves the purely topological connected-frontier results that
`TauCeti/Geometry/Manifold/DeRham/ConnectedFrontier.lean` specialises to manifolds with vanishing
first de Rham cohomology. Under the hypothesis that, at each point of the collar, the two sides of
the bicollar lie in disjoint complementary components of its image:

* `TauCeti.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range`: the part of
  the frontier of a complementary component `Z` of `D` in `closure (interior D)` lies in the image
  of a frontier bicollar meeting `frontier Z`;
* `TauCeti.isPreconnected_frontier_connectedComponentIn_compl`: the frontier of a complementary
  component is preconnected when it is covered by frontier bicollars with closed images and
  preconnected domains;
* `TauCeti.isConnected_frontier_connectedComponentIn_compl`: the same under the additional
  hypotheses that `M` is preconnected, `z₀ ∈ Dᶜ` and `interior D` is connected (in particular
  nonempty).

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
* `TauCeti.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range`: under
  disjointness of the two complementary components at a collar point, the part of the frontier of
  a complementary component in `closure (interior D)` lies in the collar image.
* `TauCeti.isPreconnected_frontier_connectedComponentIn_compl` and
  `TauCeti.isConnected_frontier_connectedComponentIn_compl`: a frontier covered by frontier
  bicollars whose two sides at each point lie in disjoint complementary components is preconnected,
  and connected when `M` is preconnected, `z₀ ∈ Dᶜ` and `interior D` is connected.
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
theorem f_mem_frontier (c : FrontierBicollar M N D) (y : N) : c.f y ∈ frontier D :=
  c.range_subset_frontier ⟨y, rfl⟩

/-- The collared map never takes values in `interior D`. -/
@[simp]
theorem f_notMem_interior (c : FrontierBicollar M N D) (y : N) : c.f y ∉ interior D :=
  fun h => Set.disjoint_left.mp disjoint_interior_frontier h (c.f_mem_frontier y)

/-- For closed `D`, the collared map takes values in `D`. -/
@[simp]
theorem f_mem_of_isClosed (c : FrontierBicollar M N D) (hD : IsClosed D) (y : N) :
    c.f y ∈ D :=
  hD.frontier_subset (c.f_mem_frontier y)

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
      exact hDclosed.frontier_subset (c.f_mem_frontier y)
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
      (frontier_subset_closure (c.f_mem_frontier y'))
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hpcl, hpcomp⟩

end FrontierBicollar

section ConnectedFrontier

/-- **A complementary frontier meets the closure of `interior D` only along the collar image.**
Let `M` be a locally connected space, `D` a closed set with preconnected interior, and `c` a
frontier bicollar of `D` with preconnected domain and closed image. If the components of
`(range c.f)ᶜ` through the two sides of the bicollar at `y` are disjoint, and `c.f y` lies in the
frontier of the component `Z` of `Dᶜ` through `z₀`, then
`frontier Z ∩ closure (interior D) ⊆ range c.f`. -/
theorem frontier_connectedComponentIn_compl_inter_closure_interior_subset_range
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    {N : Type*} [TopologicalSpace N] [PreconnectedSpace N]
    {D : Set M} (hDclosed : IsClosed D) (hDint : IsPreconnected (interior D))
    (c : FrontierBicollar M N D) (hclosed : IsClosed (range c.f))
    {z₀ : M} {y : N}
    (hd : Disjoint (connectedComponentIn (range c.f)ᶜ (c.b (y, (1 : ℝ))))
      (connectedComponentIn (range c.f)ᶜ (c.b (y, (-1 : ℝ)))))
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    frontier (connectedComponentIn Dᶜ z₀) ∩ closure (interior D) ⊆ range c.f := by
  set Z := connectedComponentIn Dᶜ z₀
  -- The two sides of the bicollar lie in different components of the complement of its image.
  set A := connectedComponentIn (range c.f)ᶜ (c.b (y, (1 : ℝ)))
  set B := connectedComponentIn (range c.f)ᶜ (c.b (y, (-1 : ℝ)))
  have hAopen : IsOpen A := hclosed.isOpen_compl.connectedComponentIn
  have hcD : range c.f ⊆ D := c.range_subset_frontier.trans hDclosed.frontier_subset
  -- `interior D` is preconnected, contains a point of the positive side, and avoids `range c.f`.
  have hIntDsubA : interior D ⊆ A :=
    hDint.subset_connectedComponentIn
      (c.image_Ioi_subset_interior ⟨(y, (1 : ℝ)), ⟨mem_univ _, one_pos⟩, rfl⟩) (by
        intro x hx hxr
        exact Set.disjoint_left.mp disjoint_interior_frontier hx (c.range_subset_frontier hxr))
  -- `Z` is preconnected, contains a point of the negative side, and avoids `range c.f`.
  have hZsubB : Z ⊆ B := by
    have hnegZ : c.b (y, (-1 : ℝ)) ∈ Z :=
      c.image_Iio_subset_connectedComponentIn_compl_of_mem_frontier hy
        ⟨(y, (-1 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩
    have hZsub : Z ⊆ (range c.f)ᶜ := by
      intro x hx hxr
      exact connectedComponentIn_subset Dᶜ z₀ hx (hcD hxr)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hnegZ hZsub
  -- `x` lies in `closure A ∩ closure B`, hence in `frontier A`, which is contained in `range c.f`.
  intro x hx
  have hxA : x ∈ closure A := closure_mono hIntDsubA hx.2
  have hxB : x ∈ closure B := closure_mono hZsubB hx.1.1
  have hclA : closure A = A ∪ range c.f :=
    c.isBicollar.closure_connectedComponentIn_compl_range_apply y one_ne_zero
  exact (hclA.subset hxA).resolve_left
    (disjoint_right.mp (hd.closure_right hAopen) hxB)

/-- **Preconnected frontier of a complementary component.** Let `M` be a locally connected space,
`D` a closed set with preconnected interior, and `Z` the component of `Dᶜ` through `z₀`. If the
frontier of `Z` is covered by frontier bicollars of `D` with closed images and preconnected
domains, and at each collar point the two sides of the bicollar lie in disjoint components of the
complement of its image, then that frontier is preconnected. -/
theorem isPreconnected_frontier_connectedComponentIn_compl
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    {D : Set M} (hDclosed : IsClosed D) (hDint : IsPreconnected (interior D))
    (c : ∀ i, FrontierBicollar M (N i) D) (hclosed : ∀ i, IsClosed (range (c i).f))
    (hd : ∀ i (y : N i), Disjoint (connectedComponentIn (range (c i).f)ᶜ ((c i).b (y, (1 : ℝ))))
      (connectedComponentIn (range (c i).f)ᶜ ((c i).b (y, (-1 : ℝ)))))
    {z₀ : M}
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsPreconnected (frontier (connectedComponentIn Dᶜ z₀)) := by
  let Z := connectedComponentIn Dᶜ z₀
  by_cases hne : (frontier Z).Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨i, hpi⟩ := mem_iUnion.mp (hcover hp)
    obtain ⟨y₁, hy₁⟩ := hpi
    have hy₁fr : (c i).f y₁ ∈ frontier Z := by rwa [hy₁]
    have hi_sub : range (c i).f ⊆ frontier Z :=
      (c i).range_subset_frontier_connectedComponentIn_compl_of_mem_frontier hy₁fr
    have hfron_sub : frontier Z ⊆ range (c i).f := by
      intro q hq
      obtain ⟨j, hqj⟩ := mem_iUnion.mp (hcover hq)
      obtain ⟨y₂, hy₂⟩ := hqj
      have hq_cl : q ∈ closure (interior D) := by
        rw [← hy₂]
        exact (c j).range_subset_closure_interior ⟨y₂, rfl⟩
      exact frontier_connectedComponentIn_compl_inter_closure_interior_subset_range hDclosed hDint
        (c i) (hclosed i) (hd i y₁) hy₁fr ⟨hq, hq_cl⟩
    have heq : frontier Z = range (c i).f := subset_antisymm hfron_sub hi_sub
    rw [heq]
    exact isPreconnected_range (c i).isBicollar.continuous
  · have hempty : frontier Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    exact isPreconnected_empty

/-- **Connected frontier of a complementary component.** Let `M` be a preconnected, locally
connected space, `D` a closed set with connected interior (in particular nonempty), and `Z` the
component of `Dᶜ` through `z₀ ∈ Dᶜ`. If the frontier of `Z` is covered by frontier bicollars of `D`
with closed images and preconnected domains, and at each collar point the two sides of the bicollar
lie in disjoint components of the complement of its image, then that frontier is connected. -/
theorem isConnected_frontier_connectedComponentIn_compl
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] [PreconnectedSpace M]
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    {D : Set M} (hDclosed : IsClosed D) (hDint : IsConnected (interior D))
    (c : ∀ i, FrontierBicollar M (N i) D) (hclosed : ∀ i, IsClosed (range (c i).f))
    (hd : ∀ i (y : N i), Disjoint (connectedComponentIn (range (c i).f)ᶜ ((c i).b (y, (1 : ℝ))))
      (connectedComponentIn (range (c i).f)ᶜ ((c i).b (y, (-1 : ℝ)))))
    {z₀ : M} (hz₀ : z₀ ∈ Dᶜ)
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsConnected (frontier (connectedComponentIn Dᶜ z₀)) :=
  ⟨nonempty_frontier_connectedComponentIn_compl (hDint.nonempty.mono interior_subset) hz₀,
    isPreconnected_frontier_connectedComponentIn_compl hDclosed hDint.isPreconnected c hclosed hd
      hcover⟩

end ConnectedFrontier

end TauCeti
