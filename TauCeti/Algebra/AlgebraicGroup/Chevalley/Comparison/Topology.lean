/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Comparison.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology

/-!
# Continuity of the comparison of Chevalley data

Let `D` and `E` be Chevalley data of the same type with `Λ(E) ≤ Λ(D)`, and `A` a topological ring.
The points `D(A)` and `E(A)` are topological groups, as subgroups of the general linear groups over
`A`. The comparison `D(A) → E(A)` is given by a homomorphism of coordinate algebras, so it is
continuous.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.continuous_comparisonPoints`: the comparison is continuous.
-/

public section

open Topology

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} (E : ChevalleyDatum t ht)

/-- **The comparison of Chevalley data is continuous** on points over a topological ring. -/
@[fun_prop]
theorem continuous_comparisonPoints (h : E.weightLattice ≤ D.weightLattice) (A : Type*)
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (D.comparisonPoints E h A) := by
  have hD := (D.pointsPresentation A).isHomeomorph_mulEquiv
  have hE := (E.pointsPresentation A).isHomeomorph_mulEquiv
  refine hD.isQuotientMap.continuous_iff.2 ?_
  refine (hE.continuous.comp
    (BialgHom.continuous_mapDomain (D.comparisonCoordinateMap E h).hom)).congr fun q ↦ ?_
  exact mulEquiv_mapDomain_comparisonCoordinateMap E h A q

end TauCeti.DynkinType.ChevalleyDatum
