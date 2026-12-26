/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Separation
public import TauCeti.Geometry.Manifold.LocallyFlat.FrontierBicollar
import TauCeti.Geometry.Manifold.Topology

/-!
# Connected frontiers of complementary components

Let `M` be a finite-dimensional, Hausdorff, sigma-compact smooth manifold with `H¹_dR(M) = 0`,
`D ⊆ M` a closed set whose interior is preconnected, and `Z` a component of `M \ D`. This file
describes how frontier bicollars of `D` can meet the frontier of `Z`. If the frontier of a
complementary component is covered by frontier bicollars with closed images and preconnected
domains, then that frontier is preconnected
(`TauCeti.isPreconnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`).
It is connected when moreover `M` is preconnected, `Z` is chosen through a point of `Dᶜ` and
`interior D` is connected (in particular nonempty)
(`TauCeti.isConnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`).

The proofs are topological; `H¹_dR(M) = 0` enters only through the disjointness of the two sides of
each bicollar in the complement of its image. The topological results are proved first, for
locally connected `M`, in `TauCeti/Geometry/Manifold/LocallyFlat/FrontierBicollar.lean`:

* `TauCeti.FrontierBicollar.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range`:
  if `D` is closed with preconnected interior and a frontier bicollar of `D` with closed image and
  preconnected domain meets `frontier Z` at `c.f y`, and the components of `(range c.f)ᶜ` through
  its two sides at `y` are disjoint, then the part of `frontier Z` in `closure (interior D)` lies in
  `range c.f`;
* `TauCeti.FrontierBicollar.isPreconnected_frontier_connectedComponentIn_compl_of_cover` and
  `TauCeti.FrontierBicollar.isConnected_frontier_connectedComponentIn_compl_of_cover`: the covering
  results under the corresponding disjointness hypothesis at every collar point.

The results of this file are short corollaries: with `H¹_dR(M) = 0`, the components of
`(range c.f)ᶜ` through `c.b (y, 1)` and `c.b (y, -1)` are disjoint by
`TauCeti.IsBicollar.disjoint_connectedComponentIn_compl_range_of_subsingleton_deRhamCohomology`
from `TauCeti/Geometry/Manifold/DeRham/Separation.lean`.

All three results below assume that `M` is finite-dimensional, Hausdorff and sigma-compact and
`I`-smooth, with `H¹_dR(M) = 0`; their statements record these hypotheses. Compactness of the
domains of the bicollars is not required: closedness of the images of their maps suffices in all
three results below.

The results are stated for an explicit `TauCeti.FrontierBicollar M N D`, defined in
`TauCeti/Geometry/Manifold/LocallyFlat/FrontierBicollar.lean`, which packages a map `f : N → M`
with a bicollar `b`, its positive side in `interior D` and its negative side in `Dᶜ`; the image of
`f` lies in `frontier D` by `TauCeti.FrontierBicollar.range_subset_frontier`. Additional hypotheses
are imposed per theorem: preconnectedness of the domain `N` and closedness of the image of `f`; in
the connected case also preconnectedness of `M`, a chosen base point `z₀ ∈ Dᶜ` and connectedness of
`interior D` (in particular its nonemptiness). The covering results follow because the image of
every frontier bicollar lies in `closure (interior D)`.

## Main results

* `TauCeti.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range_of_subsingleton_deRhamCohomology`:
  under `H¹_dR(M) = 0`, the part of the frontier of a complementary component lying in
  `closure (interior D)` is contained in the image of any frontier bicollar of `D` with closed image
  and preconnected domain that meets it.
* `TauCeti.isPreconnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`:
  the frontier of a complementary component is preconnected when it is covered by frontier
  bicollars of `D` with closed images and preconnected domains.
* `TauCeti.isConnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology`:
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
theorem frontier_connectedComponentIn_compl_inter_closure_interior_subset_range_of_subsingleton_deRhamCohomology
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
  exact c.frontier_connectedComponentIn_compl_inter_closure_interior_subset_range hDclosed hDint
    hclosed
    (c.isBicollar.disjoint_connectedComponentIn_compl_range_of_subsingleton_deRhamCohomology
      hH hclosed y) hy

/-- **Preconnected frontier of a complementary component.** Let `M` be a finite-dimensional,
Hausdorff, sigma-compact smooth manifold with `H¹_dR(M) = 0`, `D` a closed set with preconnected
interior, and `Z` the component of `M \ D` through `z₀`. If the frontier of `Z` is covered by
frontier bicollars of `D` with closed images and preconnected domains, then that frontier is
preconnected. -/
theorem isPreconnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsPreconnected (interior D))
    (c : ∀ i, FrontierBicollar M (N i) D)
    (hclosed : ∀ i, IsClosed (range (c i).f))
    {z₀ : M}
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsPreconnected (frontier (connectedComponentIn Dᶜ z₀)) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  exact FrontierBicollar.isPreconnected_frontier_connectedComponentIn_compl_of_cover c hDclosed
    hDint hclosed
    (fun i y =>
      (c i).isBicollar.disjoint_connectedComponentIn_compl_range_of_subsingleton_deRhamCohomology
        hH (hclosed i) y)
    hcover

/-- **Connected frontier of a complementary component.** Let `M` be a preconnected,
finite-dimensional, Hausdorff, sigma-compact smooth manifold with `H¹_dR(M) = 0`, `D` a closed set
with connected interior (in particular nonempty), and `Z` the component of `M \ D` through
`z₀ ∈ Dᶜ`. If the frontier of `Z` is covered by frontier bicollars of `D` with closed images and
preconnected domains, then that frontier is connected. -/
theorem isConnected_frontier_connectedComponentIn_compl_of_subsingleton_deRhamCohomology
    {ι : Type*} {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, PreconnectedSpace (N i)]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M]
    (hH : Subsingleton (deRhamCohomology I M 1)) {D : Set M} (hDclosed : IsClosed D)
    (hDint : IsConnected (interior D))
    (c : ∀ i, FrontierBicollar M (N i) D)
    (hclosed : ∀ i, IsClosed (range (c i).f))
    {z₀ : M} (hz₀ : z₀ ∈ Dᶜ)
    (hcover : frontier (connectedComponentIn Dᶜ z₀) ⊆ ⋃ i, range (c i).f) :
    IsConnected (frontier (connectedComponentIn Dᶜ z₀)) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  exact FrontierBicollar.isConnected_frontier_connectedComponentIn_compl_of_cover c hDclosed
    hDint hclosed
    (fun i y =>
      (c i).isBicollar.disjoint_connectedComponentIn_compl_range_of_subsingleton_deRhamCohomology
        hH (hclosed i) y)
    hz₀ hcover

end ConnectedFrontier

end TauCeti
