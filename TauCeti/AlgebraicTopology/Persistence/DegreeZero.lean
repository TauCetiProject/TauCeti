/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.SimplicialFiltration
public import TauCeti.AlgebraicTopology.SimplicialComplex.Graph
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PathComponents
import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The rank invariant of a filtration in degree zero

Zeroth singular homology is free on the path components, so a structure map `H₀(F s) → H₀(F t)` of
the persistent homology of a filtration `F` is surjective when every path component of `F t` meets
`F s`, and its rank is then the number of path components of `F t`. For a filtration by simplicial
complexes that all have the same vertices this is the number of connected components of the edge
graph of the complex at level `t`.

## Main results

* `TauCeti.rankInv_setFiltrationModule_zero`: the rank invariant in degree zero of a filtration by
  subsets, when no path component appears after `s`.
* `TauCeti.rankInv_complexFiltrationModule_zero`: the rank invariant in degree zero of a filtration
  by precomplexes, when every vertex is present at `s`.
-/

public section

noncomputable section

open CategoryTheory
open _root_.PreAbstractSimplicialComplex

namespace TauCeti

variable (R : Type) [Ring R] [StrongRankCondition R]

/-- **The rank invariant in degree zero counts path components.** If `s ≤ t` and every point of
`F t` is joined inside `F t` to a point of `F s`, the rank of `H₀(F s; R) → H₀(F t; R)` is the
number of path components of `F t`, which is `⊤` when there are infinitely many. -/
theorem rankInv_setFiltrationModule_zero {X : Type} [TopologicalSpace X] {F : ℝ → Set X}
    (hF : Monotone F) {s t : ℝ} (hst : s ≤ t) (h : ∀ y ∈ F t, ∃ x ∈ F s, JoinedIn (F t) x y) :
    rankInv (setFiltrationModule R F hF 0) s t = ENat.card (ZerothHomotopy (F t)) := by
  have hepi : Epi ((setFiltrationModule R F hF 0).map (homOfLE hst)) := by
    rw [setFiltrationModule_map]
    refine TauCeti.epi_singularHomologyMap_zero_of_forall_exists_joined _ _ fun y ↦ ?_
    obtain ⟨x, hx, hxy⟩ := h y.val y.property
    exact ⟨⟨x, hx⟩, hxy.joined_subtype⟩
  rw [rankInv_of_le _ hst, LinearMap.rank,
    rank_range_of_surjective _ ((ModuleCat.epi_iff_surjective _).mp hepi), setFiltrationModule_obj,
    rank_singularHomology_zero, Cardinal.toENat_mk]

/-- For a monotone family `L` of precomplexes on `ι` and `s ≤ t`, if every element of `ι` is a
vertex of `L s`, the rank of `H₀(L s; R) → H₀(L t; R)` is the number of connected components of the
edge graph of `L t`, which is `⊤` when there are infinitely many. -/
theorem rankInv_complexFiltrationModule_zero {ι : Type} [DecidableEq ι]
    {L : ℝ → PreAbstractSimplicialComplex ι} (hL : Monotone L) {s t : ℝ} (hst : s ≤ t)
    (hs : ∀ v, {v} ∈ L s) :
    rankInv (complexFiltrationModule R L hL 0) s t =
      ENat.card (L t).edgeGraph.ConnectedComponent := by
  rw [complexFiltrationModule_def, rankInv_setFiltrationModule_zero R _ hst,
    ENat.card_congr (zerothHomotopyFacePointsEquiv fun v ↦ hL hst (hs v))]
  intro y hy
  obtain ⟨v, hv⟩ := AbstractSimplicialComplex.support_nonempty _ y
  exact ⟨AbstractSimplicialComplex.vertex _ v, by simpa [mem_facePoints] using hs v,
    (joinedIn_facePoints_vertex hy hv).symm⟩

end TauCeti
