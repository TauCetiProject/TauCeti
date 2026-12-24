/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Separation
public import TauCeti.Geometry.Manifold.LocallyFlat.FrontierBicollar
import TauCeti.Topology.ConnectedComponents
import TauCeti.Geometry.Manifold.Topology

/-!
# Connected frontiers of complementary components

Let `M` be a finite-dimensional, Hausdorff, sigma-compact smooth manifold with `H¹_dR(M) = 0`,
`D ⊆ M` a closed set whose interior is preconnected, and `Z` a component of `M \ D`. This file
describes how frontier bicollars of `D` can meet the frontier of `Z`. If the frontier of a
complementary component is covered by frontier bicollars with closed images and preconnected
domains, then that frontier is preconnected
(`Subsingleton.isPreconnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`).
It is connected when moreover `M` is preconnected, `Z` is chosen through a point of `Dᶜ` and
`interior D` is connected (in particular nonempty)
(`Subsingleton.isConnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`).

All three results below assume that `M` is finite-dimensional, Hausdorff and sigma-compact and
`I`-smooth, with `H¹_dR(M) = 0`; their statements record these hypotheses. Compactness of the
domains of the bicollars is not required: closedness of the images of their maps suffices in all
three results below.

The key topological input is that if a frontier bicollar with closed image and preconnected domain
meets the frontier of `Z`, then the part of that frontier in `closure (interior D)` lies in the
image of the bicollar:
`Subsingleton.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range_of_subsingleton_deRhamCohomology`
states `frontier Z ∩ closure (interior D) ⊆ range c.f` for such a bicollar. The covering results
follow because the image of every frontier bicollar lies in `closure (interior D)`.

The results are stated for an explicit `TauCeti.FrontierBicollar M N D`, defined in
`TauCeti/Geometry/Manifold/LocallyFlat/FrontierBicollar.lean`, which packages a map `f : N → M`
with a bicollar `b`, its positive side in `interior D` and its negative side in `Dᶜ`; the image of
`f` lies in `frontier D` by `TauCeti.FrontierBicollar.range_subset_frontier`. Additional hypotheses
are imposed per theorem: preconnectedness of the domain `N` and closedness of the image of `f`; in
the connected case also preconnectedness of `M`, a chosen base point `z₀ ∈ Dᶜ` and connectedness of
`interior D` (in particular its nonemptiness).

## Main results

* `Subsingleton.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range_of_subsingleton_deRhamCohomology`:
  under `H¹_dR(M) = 0`, the part of the frontier of a complementary component lying in
  `closure (interior D)` is contained in the image of any frontier bicollar meeting it.
* `Subsingleton.isPreconnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`:
  the frontier of a complementary component is preconnected when it is covered by frontier
  bicollars of `D` with closed images and preconnected domains.
* `Subsingleton.isConnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`:
  the same under the additional hypotheses that `M` is preconnected, `z₀ ∈ Dᶜ` and `interior D` is
  connected (in particular nonempty).

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6 (Theorem 12). This file formalizes the connectedness part of the step in
  their exhaustion proof where each complementary component of a stage has a single boundary
  component, conditional on a given cover of its frontier by frontier bicollars with closed images
  and preconnected domains. The cohomology hypothesis `H¹_dR(M) = 0` is implied by simple
  connectivity, not equivalent to it.
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

section ConnectedFrontier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- **A complementary frontier meets the closure of `interior D` only along the collar image.**
Let `M` be a finite-dimensional, Hausdorff, sigma-compact smooth manifold with `H¹_dR(M) = 0`,
`D` a closed set with preconnected interior, and `c` a frontier bicollar of `D` with closed image
and preconnected domain. If `c.f y` lies in the frontier of the component `Z` of `M \ D` through
`z₀`, then
`frontier Z ∩ closure (interior D) ⊆ range c.f`. -/
theorem _root_.Subsingleton.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range_of_subsingleton_deRhamCohomology
    [TopologicalSpace N]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsPreconnected (interior D)) [PreconnectedSpace N]
    (c : FrontierBicollar M N D) (hclosed : IsClosed (range c.f))
    {z₀ : M} {y : N}
    (hy : c.f y ∈ frontier (connectedComponentIn Dᶜ z₀)) :
    frontier (connectedComponentIn Dᶜ z₀) ∩ closure (interior D) ⊆ range c.f := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  set Z := connectedComponentIn Dᶜ z₀
  -- The two sides of the bicollar lie in different components of the complement of its image.
  set A := connectedComponentIn (range c.f)ᶜ (c.b (y, (1 : ℝ)))
  set B := connectedComponentIn (range c.f)ᶜ (c.b (y, (-1 : ℝ)))
  have hABdisj : Disjoint A B :=
    c.isBicollar.disjoint_connectedComponentIn_compl_range_of_subsingleton_deRhamCohomology
      hH hclosed y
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
    (disjoint_right.mp (hABdisj.closure_right hAopen) hxB)

/-- **Preconnected frontier of a complementary component.** Let `M` be a finite-dimensional,
Hausdorff, sigma-compact smooth manifold with `H¹_dR(M) = 0`, `D` a closed set with preconnected
interior, and `Z` the component of `M \ D` through `z₀`. If the frontier of `Z` is covered by
frontier bicollars of `D` with closed images and preconnected domains, then that frontier is
preconnected. -/
theorem _root_.Subsingleton.isPreconnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsPreconnected (interior D))
    (c : ∀ i, FrontierBicollar M (N i) D)
    (hclosed : ∀ i, IsClosed (range (c i).f))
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
      exact hH.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range_of_subsingleton_deRhamCohomology
        hDclosed hDint (c i) (hclosed i) hy₁fr ⟨hq, hq_cl⟩
    have heq : frontier Z = range (c i).f := subset_antisymm hfron_sub hi_sub
    rw [heq]
    exact isPreconnected_range (c i).isBicollar.continuous
  · have hempty : frontier Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    exact isPreconnected_empty

/-- **Connected frontier of a complementary component.** Let `M` be a preconnected,
finite-dimensional, Hausdorff, sigma-compact smooth manifold with `H¹_dR(M) = 0`, `D` a closed set
with connected interior (in particular nonempty), and `Z` the component of `M \ D` through
`z₀ ∈ Dᶜ`. If the frontier of `Z` is covered by frontier bicollars of `D` with closed images and
preconnected domains, then that frontier is connected. -/
theorem _root_.Subsingleton.isConnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsConnected (interior D))
    (c : ∀ i, FrontierBicollar M (N i) D)
    (hclosed : ∀ i, IsClosed (range (c i).f))
    {z₀ : M} (hz₀ : z₀ ∈ Dᶜ)
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsConnected (frontier (connectedComponentIn Dᶜ z₀)) :=
  ⟨nonempty_frontier_connectedComponentIn_compl (hDint.nonempty.mono interior_subset) hz₀,
    hH.isPreconnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology
      hDclosed hDint.isPreconnected c hclosed hcover⟩

end ConnectedFrontier

end TauCeti
