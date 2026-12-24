/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Separation
public import TauCeti.Geometry.Manifold.LocallyFlat.BoundaryComponent
public import TauCeti.Topology.ConnectedComponents
import TauCeti.Geometry.Manifold.Topology

/-!
# Connected frontiers of complementary components

Let `M` be a preconnected manifold with `H¹_dR(M) = 0`, `D ⊆ M` a closed set whose interior is
preconnected, and `Z` a component of `M \ D`. This file describes how bicollared boundary
components of `D` can meet the frontier of `Z`. If the frontier of a complementary component is
covered by a family of pairwise disjoint bicollared boundary components with closed images and
preconnected domains, then that frontier is preconnected
(`Subsingleton.isPreconnected_frontier_of_boundary_components`). It is connected when moreover `M`
is preconnected and `Z` is chosen through a point of `Dᶜ`
(`Subsingleton.isConnected_frontier_of_boundary_components`).

Compactness of the boundary components is not required: closedness of the images of their maps
suffices in all three results below.

The key topological input is that two disjoint bicollared boundary components with closed images
cannot both meet the frontier of the same complementary component when `interior D` is preconnected
(`Subsingleton.not_two_bicollar_components_in_frontier`). Its proof compares the two sides of the
first bicollar, whose complementary components are disjoint by
`TauCeti.IsBicollar.disjoint_connectedComponentIn_compl_range_of_subsingleton_deRhamCohomology`),
with the preconnected sets `Z` and `interior D`: the positive side of the second bicollar lies in
`interior D`, while its image lies in the closure of `Z`, forcing that image into the frontier of
the positive side of the first bicollar, which is disjoint from the image of the second.

The results are stated for an explicit `TauCeti.BoundaryComponentData M N D`, which packages a map
`f : N → M` with a bicollar `b`, its image contained in `frontier D`, its positive side in
`interior D` and its negative side in `Dᶜ`. Additional hypotheses are imposed per theorem:
preconnectedness of the domain `N`, closedness of the image of `f`, and in the connected case
preconnectedness of `M` together with a chosen base point of `Dᶜ`.

## Main results

* `TauCeti.BoundaryComponentData`: bicollar data for a bicollared subset of `frontier D` with
  prescribed positive and negative sides.
* `Subsingleton.not_two_bicollar_components_in_frontier`: under `H¹_dR(M) = 0`, two disjoint
  bicollared boundary components with closed images cannot both meet the frontier of the same
  complementary component, provided `interior D` is preconnected.
* `Subsingleton.isPreconnected_frontier_of_boundary_components` and
  `Subsingleton.isConnected_frontier_of_boundary_components`: the frontier of a complementary
  component is preconnected, respectively connected, when it is covered by disjoint bicollared
  boundary components of `D` with closed images.
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

section ConnectedFrontier

variable {E H M N₁ N₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- **Two boundary components cannot both lie in the frontier of one complementary component.**
Let `M` be a manifold with `H¹_dR(M) = 0`, `D` a closed set with preconnected interior, and `Z` a
component of `M \ D`. Suppose `c₁` and `c₂` are disjoint bicollared boundary components of `D`,
with `c₁` having preconnected domain and closed image, and suppose `c₁.f y₁` and `c₂.f y₂` both
lie in `frontier Z`. Then `interior D` lies in the positive component of the complement of
`range c₁.f`, while `Z` lies in the negative component. The positive side of `c₂` lies in
`interior D`, so `c₂.f y₂`, which also lies in the closure of `Z`, lies in both closures. The
frontier of the positive component is contained in `range c₁.f`, contradicting that the ranges of
`c₁` and `c₂` are disjoint. -/
theorem _root_.Subsingleton.not_two_bicollar_components_in_frontier
    [TopologicalSpace N₁] [TopologicalSpace N₂]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsPreconnected (interior D)) [PreconnectedSpace N₁]
    (c₁ : BoundaryComponentData M N₁ D) (c₂ : BoundaryComponentData M N₂ D)
    (hclosed₁ : IsClosed (range c₁.f))
    (hdisj : Disjoint (range c₁.f) (range c₂.f)) {z₀ : M}
    {y₁ : N₁} {y₂ : N₂}
    (hy₁ : c₁.f y₁ ∈ frontier (connectedComponentIn Dᶜ z₀))
    (hy₂ : c₂.f y₂ ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    False := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  set Z := connectedComponentIn Dᶜ z₀
  -- The two sides of the first bicollar lie in different components of the complement of its
  -- image.
  set A := connectedComponentIn (range c₁.f)ᶜ (c₁.b (y₁, (1 : ℝ)))
  set B := connectedComponentIn (range c₁.f)ᶜ (c₁.b (y₁, (-1 : ℝ)))
  have hABdisj : Disjoint A B :=
    c₁.isBicollar.disjoint_connectedComponentIn_compl_range_of_subsingleton_deRhamCohomology
      hH hclosed₁ y₁
  have hAopen : IsOpen A := hclosed₁.isOpen_compl.connectedComponentIn
  have hBopen : IsOpen B := hclosed₁.isOpen_compl.connectedComponentIn
  have hclAeq : closure A = A ∪ range c₁.f :=
    c₁.isBicollar.closure_connectedComponentIn_compl_range_apply y₁ one_ne_zero
  have hclBeq : closure B = B ∪ range c₁.f :=
    c₁.isBicollar.closure_connectedComponentIn_compl_range_apply y₁ (t := -1) (by norm_num)
  have hposA : c₁.b '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ A :=
    c₁.isBicollar.image_subset_connectedComponentIn isPreconnected_Ioi (lt_irrefl 0) y₁
      (mem_Ioi.mpr one_pos)
  have hnegB : c₁.b '' (univ ×ˢ Iio (0 : ℝ)) ⊆ B :=
    c₁.isBicollar.image_subset_connectedComponentIn isPreconnected_Iio (lt_irrefl 0) y₁
      (mem_Iio.mpr (by norm_num))
  have hc₁D : range c₁.f ⊆ D := c₁.range_subset_frontier.trans hDclosed.frontier_subset
  -- `interior D` is preconnected and contains a point of `A`, hence lies in `A`.
  have hIntDsubA : interior D ⊆ A := by
    have hrange : interior D ⊆ (range c₁.f)ᶜ := fun x hx hxr =>
      Set.disjoint_left.mp disjoint_interior_frontier hx (c₁.range_subset_frontier hxr)
    have hcover : interior D ⊆ A ∪ (closure A)ᶜ := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · refine Or.inr fun hxcl => ?_
        exact hrange hx ((hclAeq ▸ hxcl : x ∈ A ∪ range c₁.f).resolve_left hxA)
    have hmeet : (interior D ∩ A).Nonempty :=
      ⟨c₁.b (y₁, (1 / 2 : ℝ)),
        c₁.positive_side_subset ⟨(y₁, (1 / 2 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩,
        hposA ⟨(y₁, (1 / 2 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩⟩
    exact hDint.subset_left_of_subset_union hAopen isClosed_closure.isOpen_compl
      (by rw [disjoint_left]; intro x hxA hxAc; exact hxAc (subset_closure hxA)) hcover hmeet
  -- `Z` is preconnected and contains a point of `B`, hence lies in `B`.
  have hZsubB : Z ⊆ B := by
    have hZpre : IsPreconnected Z := isPreconnected_connectedComponentIn
    have hneg1Z : c₁.b (y₁, -(1 / 2 : ℝ)) ∈ Z :=
      c₁.negative_strip_subset_of_frontier hDclosed one_pos (Z := Z) rfl hy₁
        ⟨(y₁, -(1 / 2 : ℝ)), ⟨mem_univ _, ⟨by norm_num, by norm_num⟩⟩, rfl⟩
    have hneg1B : c₁.b (y₁, -(1 / 2 : ℝ)) ∈ B :=
      hnegB ⟨(y₁, -(1 / 2 : ℝ)), ⟨mem_univ _, by norm_num⟩, rfl⟩
    have hcover : Z ⊆ B ∪ (closure B)ᶜ := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · refine Or.inr fun hxcl => ?_
        have hxr : x ∈ range c₁.f :=
          ((hclBeq ▸ hxcl : x ∈ B ∪ range c₁.f).resolve_left hxB)
        exact (connectedComponentIn_subset Dᶜ z₀ hx) (hc₁D hxr)
    have hmeet : (Z ∩ B).Nonempty := ⟨_, hneg1Z, hneg1B⟩
    exact hZpre.subset_left_of_subset_union hBopen isClosed_closure.isOpen_compl
      (by rw [disjoint_left]; intro x hxB hxAc; exact hxAc (subset_closure hxB)) hcover hmeet
  -- The positive side of the second bicollar lies in `A`; its image `c₂.f y₂` lies in both
  -- closures `closure A` and `closure B`.
  have hc₂posA : c₂.b '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ A :=
    c₂.positive_side_subset.trans hIntDsubA
  have hclA : c₂.f y₂ ∈ closure A := by
    have h := c₂.isBicollar.apply_mem_closure_image (s := Ioi (0 : ℝ)) (by simp) y₂
    exact closure_mono hc₂posA h
  have hclB : c₂.f y₂ ∈ closure B := closure_mono hZsubB hy₂.1
  have hBsubA : B ⊆ Aᶜ := fun x hx hxA => Set.disjoint_left.mp hABdisj hxA hx
  have hfront : c₂.f y₂ ∈ frontier A := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hclA, closure_mono hBsubA hclB⟩
  -- The frontier of `A` is contained in the image of `c₁`, which is disjoint from `range c₂.f`.
  have hfrontA_sub : frontier A ⊆ range c₁.f := by
    intro x hx
    rw [frontier_eq_closure_inter_closure] at hx
    have hxnotA : x ∉ A := by
      have hxAc : x ∈ Aᶜ := by
        have hx2 := hx.2
        rwa [hAopen.isClosed_compl.closure_eq] at hx2
      exact hxAc
    have hxcl : x ∈ A ∪ range c₁.f := hclAeq ▸ hx.1
    exact hxcl.resolve_left hxnotA
  exact Set.disjoint_left.mp hdisj (hfrontA_sub hfront) ⟨y₂, rfl⟩

/-- **Connected frontier of a complementary component.** Let `M` be a manifold with
`H¹_dR(M) = 0`, `D` a closed set with preconnected interior, and `Z` the component of `M \ D`
through `z₀`. If the frontier of `Z` is covered by pairwise disjoint bicollared boundary
components of `D` with closed images and preconnected domains, then that frontier is preconnected.
Each component meeting the frontier is wholly contained in it by
`TauCeti.BoundaryComponentData.range_subset_frontier_of_mem_frontier`, so two different
components cannot both meet it by `Subsingleton.not_two_bicollar_components_in_frontier`. -/
theorem _root_.Subsingleton.isPreconnected_frontier_of_boundary_components {ι : Type*}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsPreconnected (interior D))
    (c : ∀ i, BoundaryComponentData M (N i) D)
    (hclosed : ∀ i, IsClosed (range (c i).f))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) {z₀ : M}
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsPreconnected (frontier (connectedComponentIn Dᶜ z₀)) := by
  let Z := connectedComponentIn Dᶜ z₀
  by_cases hne : (frontier Z).Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨i, hpi⟩ := mem_iUnion.mp (hcover hp)
    obtain ⟨y₁, hy₁⟩ := hpi
    have hy₁fr : (c i).f y₁ ∈ frontier (connectedComponentIn Dᶜ z₀) := by rwa [hy₁]
    have hi_sub : range (c i).f ⊆ frontier (connectedComponentIn Dᶜ z₀) :=
      (c i).range_subset_frontier_of_mem_frontier hDclosed hy₁fr
    have hfron_sub : frontier (connectedComponentIn Dᶜ z₀) ⊆ range (c i).f := by
      intro q hq
      obtain ⟨j, hqj⟩ := mem_iUnion.mp (hcover hq)
      by_contra hqnot
      have hne_ji : j ≠ i := by
        intro hji
        exact hqnot (hji ▸ hqj)
      obtain ⟨y₂, hy₂⟩ := hqj
      have hy₂fr : (c j).f y₂ ∈ frontier (connectedComponentIn Dᶜ z₀) := by rwa [hy₂]
      exact hH.not_two_bicollar_components_in_frontier hDclosed hDint (c i) (c j)
        (hclosed i) (hdisj i j (Ne.symm hne_ji)) hy₁fr hy₂fr
    have heq : frontier (connectedComponentIn Dᶜ z₀) = range (c i).f :=
      subset_antisymm hfron_sub hi_sub
    rw [heq]
    have hcont : Continuous (c i).f := (c i).isBicollar.continuous
    exact isPreconnected_range hcont
  · have hempty : frontier (connectedComponentIn Dᶜ z₀) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    exact isPreconnected_empty

/-- **The frontier of a complementary component is connected.** Let `M` be a preconnected manifold
with `H¹_dR(M) = 0`, `D` a closed set with connected interior, and `Z` the component of `M \ D`
through `z₀ ∈ Dᶜ`. If the frontier of `Z` is covered by pairwise disjoint bicollared boundary
components of `D` with closed images and preconnected domains, then that frontier is connected.
Nonemptiness follows from `D.Nonempty` (implied by nonempty `interior D`), `z₀ ∈ Dᶜ` and
preconnectedness of `M`; preconnectedness is
`Subsingleton.isPreconnected_frontier_of_boundary_components`. -/
theorem _root_.Subsingleton.isConnected_frontier_of_boundary_components {ι : Type*}
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsConnected (interior D))
    (c : ∀ i, BoundaryComponentData M (N i) D)
    (hclosed : ∀ i, IsClosed (range (c i).f))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (c i).f) (range (c j).f)) {z₀ : M}
    (hz₀ : z₀ ∈ Dᶜ)
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsConnected (frontier (connectedComponentIn Dᶜ z₀)) :=
  ⟨nonempty_frontier_connectedComponentIn_compl (hDint.nonempty.mono interior_subset) hz₀,
    hH.isPreconnected_frontier_of_boundary_components hDclosed hDint.isPreconnected c hclosed
      hdisj hcover⟩

end ConnectedFrontier

end TauCeti
