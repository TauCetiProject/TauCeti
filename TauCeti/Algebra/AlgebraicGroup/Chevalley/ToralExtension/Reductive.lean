/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Cover
import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Root.Groups
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Reductive

/-!
# The group scheme of a toral extension is reductive

The group scheme `G` over `ℤ` of a toral extension `E` of a Chevalley datum is reductive: it is
smooth, and its geometric fibres are connected reductive groups, in every characteristic. If the
torus has rank `r`, then `ToralExtension.splitMaximalTorus` is a split maximal torus of `G`, and
`ToralExtension.rootGroups` is a system of root groups for this torus and the root datum of `E`. So
`G` is a split reductive group scheme with the root datum `ToralExtension.coordinateRootDatum`.

## Main results

* `ToralExtension.reductiveCommHopfAlgPropertyOver_coordinateHopfAlgebra`:
  the group scheme of a toral extension is reductive over `ℤ`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXV, Théorème 1.1.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13 and §6.3.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {r : ℕ}
  (E : D.ToralExtension (Fin r))

/-- **The group scheme of a toral extension is a reductive group scheme over `ℤ`**: it is smooth,
and its geometric fibres are connected reductive groups. -/
theorem reductiveCommHopfAlgPropertyOver_coordinateHopfAlgebra :
    reductiveCommHopfAlgPropertyOver ℤ (FiniteTypeCommHopfAlgCat.of ℤ E.coordinateHopfAlgebra) :=
  E.rootGroups.reductiveCommHopfAlgPropertyOver_of_range_sup_eq_top fun k _ _ _ ↦
    E.range_mapDomain_sup_iSup_range_rootPoints_eq_top k

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
