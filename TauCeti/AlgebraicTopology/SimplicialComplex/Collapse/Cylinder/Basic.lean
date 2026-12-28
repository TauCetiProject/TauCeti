/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Product
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cylinder.Endpoint

/-!
# Collapsing ordered simplicial cylinders

The ordered cylinder of a finite cone collapses to the pair of the apex with the terminal interval
vertex: the cylinder collapses onto the copy of the cone at the terminal vertex, and that copy
collapses to its apex. The position of the apex in the vertex order plays no role. The full simplex
is a cone with every vertex as apex. It supplies a first nontrivial family for which the conclusion
of Zeeman's conjecture holds and checks that the ordered-product convention and the collapse API fit
together.

The ordered cylinder is the staircase triangulation from
`TauCeti.AlgebraicTopology.SimplicialComplex.Product`. The theorem that finite cones collapse is
from `TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone`, and the collapse of the cylinder
onto its terminal copy is from
`TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cylinder.Endpoint`.

## Main results

* `PreAbstractSimplicialComplex.IsCone.collapsesTo_point_orderedProd_interval_one`: the ordered
  product of a finite cone and the interval collapses to the terminal apex.
* `AbstractSimplicialComplex.collapsesTo_point_orderedCylinder_of_isCone`: a finite cone's
  ordered cylinder collapses to its terminal apex.
* `AbstractSimplicialComplex.collapsible_orderedCylinder_of_isCone`: a finite cone's ordered
  cylinder is collapsible.
* `AbstractSimplicialComplex.collapsesTo_point_orderedCylinder_top`: the cylinder of a finite full
  simplex collapses to each of its terminal vertices.
* `AbstractSimplicialComplex.collapsible_orderedCylinder_top`: the cylinder of a full simplex on a
  finite nonempty vertex type is collapsible.
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι]

/-- The ordered product of a finite cone with the interval collapses to the terminal apex. Not every
element of the vertex type need be a vertex of the cone. -/
theorem IsCone.collapsesTo_point_orderedProd_interval_one {v : ι}
    {K : PreAbstractSimplicialComplex ι} (hK : IsCone K v) (hfin : K.faces.Finite) :
    CollapsesTo (orderedProd K (⊤ : PreAbstractSimplicialComplex (Fin 2)))
      (point (v, (1 : Fin 2))) := by
  rw [← map_point (fun a ↦ (a, (1 : Fin 2)))]
  exact (collapsesTo_orderedProd_interval_one K hfin).trans
    ((hK.collapsesTo_point hfin).map _ (Prod.mk_left_injective 1))

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι]

/-- The ordered cylinder of a finite cone collapses to the corresponding terminal apex. -/
theorem collapsesTo_point_orderedCylinder_of_isCone {v : ι}
    {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite)
    (hK : PreAbstractSimplicialComplex.IsCone K.toPreAbstractSimplicialComplex v) :
    PreAbstractSimplicialComplex.CollapsesTo K.orderedCylinder.toPreAbstractSimplicialComplex
      (PreAbstractSimplicialComplex.point (v, (1 : Fin 2))) := by
  rw [orderedCylinder_toPreAbstractSimplicialComplex]
  exact hK.collapsesTo_point_orderedProd_interval_one hfin

/-- The ordered cylinder of a finite cone is collapsible. -/
theorem collapsible_orderedCylinder_of_isCone {v : ι} {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite)
    (hK : PreAbstractSimplicialComplex.IsCone K.toPreAbstractSimplicialComplex v) :
    PreAbstractSimplicialComplex.Collapsible K.orderedCylinder.toPreAbstractSimplicialComplex :=
  collapsible_orderedCylinder_of_collapsible K (hK.collapsible hfin)

/-- The ordered cylinder of a full simplex on a finite vertex type collapses to any vertex at the
terminal endpoint. -/
theorem collapsesTo_point_orderedCylinder_top [Finite ι] (v : ι) :
    PreAbstractSimplicialComplex.CollapsesTo
      (orderedCylinder (⊤ : AbstractSimplicialComplex ι)).toPreAbstractSimplicialComplex
      (PreAbstractSimplicialComplex.point (v, (1 : Fin 2))) := by
  have := Fintype.ofFinite ι
  exact collapsesTo_point_orderedCylinder_of_isCone (Set.toFinite _)
    (by simpa only [top_toPreAbstractSimplicialComplex, PreAbstractSimplicialComplex.simplex_univ]
      using PreAbstractSimplicialComplex.isCone_simplex (Finset.mem_univ v))

/-- The ordered cylinder of a full simplex on a finite nonempty vertex type is collapsible. -/
theorem collapsible_orderedCylinder_top [Finite ι] [Nonempty ι] :
    PreAbstractSimplicialComplex.Collapsible
      (orderedCylinder (⊤ : AbstractSimplicialComplex ι)).toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.collapsible_iff.mpr
    ⟨(Classical.arbitrary ι, 1), collapsesTo_point_orderedCylinder_top _⟩

end AbstractSimplicialComplex
