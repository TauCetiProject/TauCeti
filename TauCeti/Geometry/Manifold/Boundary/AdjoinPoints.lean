/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import TauCeti.Topology.Constructions.AdjoinPoints
import TauCeti.Geometry.Manifold.Boundary.LocalModels

/-!
# Adjoining the ends of rays to a one-dimensional manifold

Let `M` be a space with an atlas modelled on a one-dimensional real normed space, and let `N i` be
filters on `M`. Suppose that each `N i` is the filter of the sets containing the end of an injective
continuous ray `(a, ∞) → M`, and that `TauCeti.AdjoinPoints N`, the space `M` with one new point for
each `N i`, is Hausdorff. Then `TauCeti.AdjoinPoints N` has an atlas modelled on the half-line whose
boundary points are exactly the new points
(`TauCeti.AdjoinPoints.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq`). If it is moreover
compact, the number of new points is even (`TauCeti.AdjoinPoints.even_natCard_of_boundary_eq`).

This is how, in Morse and Floer theory, the spaces of trajectories of index two modulo translation,
and of continuation cylinders of index one, together with the once-broken ones, become compact
one-dimensional manifolds with boundary: gluing shows that the elements close to a broken one form
the end of a ray.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace TauCeti.AdjoinPoints

variable {M ι : Type*} [TopologicalSpace M] {N : ι → Filter M}

/-- **Adjoining the ends of rays to a one-dimensional manifold gives a manifold with boundary.**
Let `M` have an atlas modelled on a one-dimensional real normed space `F`, and let each `N i`
contain the interiors of its members and be the filter of the sets containing the end of an
injective continuous ray `(a, ∞) → M`. If `TauCeti.AdjoinPoints N` is Hausdorff, it has an atlas
modelled on the half-line whose boundary points are exactly the new points. The atlas is
topological: no compatibility of its charts is claimed. -/
theorem exists_chartedSpace_euclideanHalfSpace_one_boundary_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ChartedSpace F M] (hF : Module.finrank ℝ F = 1) [T2Space (AdjoinPoints N)]
    (hN : ∀ i, ∀ s ∈ N i, interior s ∈ N i)
    (hray : ∀ i, ∃ (a : ℝ) (g : Ioi a → M), Continuous g ∧ Function.Injective g ∧
      map g atTop = N i) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1) (AdjoinPoints N),
      (𝓡∂ 1).boundary (AdjoinPoints N) = range point := by
  refine _root_.TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq hF ?_ ?_
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, g, hg, hinj, hgN⟩ := hray i
    obtain ⟨S, hS, e, he⟩ := exists_homeomorph_Ico_of_map_atTop_eq (hN i) hg hinj hgN
    exact ⟨S, hS, 1, one_pos, e, he⟩
  · rintro (m | i) hm
    · exact exists_nhds_homeomorph_of_chartedSpace m
    · exact (hm ⟨i, rfl⟩).elim

/-- **The new points of a compact manifold with boundary come in pairs.** If
`TauCeti.AdjoinPoints N` is compact and Hausdorff, with an atlas modelled on the half-line whose
boundary points are exactly the new points, then there is an even number of new points. -/
theorem even_natCard_of_boundary_eq [CompactSpace (AdjoinPoints N)] [T2Space (AdjoinPoints N)]
    [ChartedSpace (EuclideanHalfSpace 1) (AdjoinPoints N)]
    (hb : (𝓡∂ 1).boundary (AdjoinPoints N) = range point) :
    Even (Nat.card ι) := by
  have heven := ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one (M := AdjoinPoints N)
  rwa [hb, ← Nat.card_coe_set_eq, Nat.card_range_of_injective point_injective] at heven

end TauCeti.AdjoinPoints
