/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Cutting
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Smoothing
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus

/-!
# The genus formula with topological component genera

For a connected marked nodal curve presented by flag-pair data `d` on components `X i`, label the
vertices of its dual graph by the topological genera `TauCeti.surfaceGenus (X i)` of the
components rather than by an arbitrary family `g : ι → ℕ`. This file records the resulting genus
formula

`pₐ = ∑ i, surfaceGenus (X i) + b₁(G)`

and its compatibility with smoothing edges and cutting at nodes.

## Main definitions

* `TauCeti.NodalGluing.dualGraphSurfaceGenus`: the dual graph of `m` labelled by
  `surfaceGenus (X i)`.

## Main results

* `TauCeti.NodalGluing.arithmeticGenus_dualGraphSurfaceGenus_eq_sum_add_firstBetti`: the genus
  formula `pₐ = ∑ surfaceGenus (X i) + b₁(G)`.
* `TauCeti.NodalGluing.arithmeticGenus_dualGraphSurfaceGenus_add_card`: the equivalent form
  `pₐ + #components = ∑ surfaceGenus (X i) + #nodes + 1`.
* `TauCeti.NodalGluing.arithmeticGenus_smoothing_dualGraphSurfaceGenus`: smoothing a set of edges
  preserves the arithmetic genus.
* `TauCeti.NodalGluing.cutComponentGenusSum`: the sum of the arithmetic genera of the cut
  components at a set of nodes.
* `TauCeti.NodalGluing.sum_arithmeticGenus_cutComponent_add_card_dualGraphSurfaceGenus`: cutting
  at a set of nodes distributes the arithmetic genus over the cut components.
-/

public section

noncomputable section

open Finset
open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

universe u v

variable {ι Flag : Type u} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
  [∀ i, ConnectedSpace (X i)] {d : FlagPairData ι Flag X} [ConnectedSpace (GluedCurve d)]
  {L : Type v}

variable [Fintype ι] [DecidableEq ι] [Fintype Flag] [DecidableEq Flag]

/-- The **dual graph of a marked nodal curve labelled by the topological genera**
`surfaceGenus (X i)` of its components. -/
abbrev dualGraphSurfaceGenus (m : Marking d L) : DualGraph.{u} L :=
  dualGraph (fun i ↦ surfaceGenus (X i)) m

/-- The genus of a vertex of `dualGraphSurfaceGenus` is the topological genus of the
corresponding component. -/
@[simp]
theorem genus_dualGraphSurfaceGenus (m : Marking d L) (i : ι) :
    (dualGraphSurfaceGenus m).genus i = surfaceGenus (X i) :=
  rfl

/-- **The genus formula with topological component genera**: the arithmetic genus of the dual
graph is the sum of the topological genera of the components plus its first Betti number. -/
theorem arithmeticGenus_dualGraphSurfaceGenus_eq_sum_add_firstBetti (m : Marking d L) :
    (dualGraphSurfaceGenus m).arithmeticGenus =
      ∑ i, surfaceGenus (X i) + (dualGraphSurfaceGenus m).firstBetti := by
  rw [DualGraph.arithmeticGenus_def]

/-- The genus formula in the form `pₐ + #components = ∑ g_i + #nodes + 1`. -/
theorem arithmeticGenus_dualGraphSurfaceGenus_add_card (m : Marking d L) :
    (dualGraphSurfaceGenus m).arithmeticGenus + Fintype.card ι =
      ∑ i, surfaceGenus (X i) + (nodeSet d).ncard + 1 := by
  simpa only [dualGraphSurfaceGenus] using
    arithmeticGenus_dualGraph_add_card (g := fun i ↦ surfaceGenus (X i)) (m := m)

/-- **Smoothing preserves the genus formula**: smoothing a set of edges of the dual graph labelled
by topological component genera does not change the arithmetic genus. -/
@[simp]
theorem arithmeticGenus_smoothing_dualGraphSurfaceGenus (m : Marking d L)
    (S : Finset (dualGraphSurfaceGenus m).Edge) :
    ((dualGraphSurfaceGenus m).smoothing S).arithmeticGenus =
      (dualGraphSurfaceGenus m).arithmeticGenus :=
  DualGraph.arithmeticGenus_smoothing (dualGraphSurfaceGenus m) S

/-- The sum of the arithmetic genera of the connected pieces obtained by cutting the dual graph
`G` at the nodes in `S`. -/
noncomputable def cutComponentGenusSum (G : DualGraph.{u} L) (S : Finset G.Edge) : ℕ :=
  ∑ x : (G.smoothing Sᶜ).Vertex, (G.cutComponent S x).arithmeticGenus

private theorem cutComponentGenusSum_add_card (G : DualGraph.{u} L) (S : Finset G.Edge) :
    cutComponentGenusSum G S + S.card + 1 =
      G.arithmeticGenus + Nat.card (G.smoothing Sᶜ).Vertex := by
  have h := G.sum_arithmeticGenus_cutComponent_add_card S
  simpa only [cutComponentGenusSum, Nat.card_eq_fintype_card] using h

/-- **Cutting distributes the genus over the cut components**: cutting at the nodes in `S`
distributes the arithmetic genus of the dual graph labelled by topological component genera. -/
theorem sum_arithmeticGenus_cutComponent_add_card_dualGraphSurfaceGenus (m : Marking d L)
    (S : Finset (dualGraphSurfaceGenus m).Edge) :
    cutComponentGenusSum (dualGraphSurfaceGenus m) S + S.card + 1 =
      (dualGraphSurfaceGenus m).arithmeticGenus +
        Nat.card ((dualGraphSurfaceGenus m).smoothing Sᶜ).Vertex :=
  cutComponentGenusSum_add_card (dualGraphSurfaceGenus m) S

end TauCeti.NodalGluing

end

end
