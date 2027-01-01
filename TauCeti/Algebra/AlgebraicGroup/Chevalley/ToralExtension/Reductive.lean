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
smooth, and its geometric fibres are connected reductive groups, in every characteristic. This holds
for a torus with coordinates indexed by any finite type.

If the coordinates are indexed by `Fin r`, that is for `E : D.ToralExtension (Fin r)`, then
`ToralExtension.splitMaximalTorus` is a split maximal torus of `G`, and `ToralExtension.rootGroups`
is a system of root groups for this torus and the root datum of `E`. So `G` is a split reductive
group scheme with the root datum `ToralExtension.coordinateRootDatum`. For other index types these
constructions apply after numbering the coordinates by `ToralExtension.map`, which does not change
`G`.

## Main results

* `ToralExtension.reductiveCommHopfAlgPropertyOver_coordinateHopfAlgebra`:
  the group scheme of a toral extension is reductive over `ℤ`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXV, Théorème 1.1.
* B. Conrad, *Reductive group schemes*, Theorem 5.1.13 and §6.3.

The proof is that of `ChevalleyDatum.reductiveCommHopfAlgPropertyOver_coordinateHopfAlgebra` in
`Chevalley.Reductive`.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum.ToralExtension

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} {κ : Type}
  [Finite κ] (E : D.ToralExtension κ)

/-- **The group scheme of a toral extension is a reductive group scheme over `ℤ`**: it is smooth,
and its geometric fibres are connected reductive groups. -/
theorem reductiveCommHopfAlgPropertyOver_coordinateHopfAlgebra :
    reductiveCommHopfAlgPropertyOver ℤ (FiniteTypeCommHopfAlgCat.of ℤ E.coordinateHopfAlgebra) := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  -- Number the coordinates of the torus. This does not change the defining ideal.
  let E' := E.map (LinearEquiv.funCongrLeft ℤ ℤ e.symm)
  have h := E'.rootGroups.reductiveCommHopfAlgPropertyOver_of_range_sup_eq_top fun k _ _ _ ↦
    E'.range_mapDomain_sup_iSup_range_rootPoints_eq_top k
  have hquot {I J : HopfIdeal ℤ (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)} (hIJ : I = J)
      [hI : Algebra.FiniteType ℤ (CommHopfAlgCat.quotient _ I)]
      [hJ : Algebra.FiniteType ℤ (CommHopfAlgCat.quotient _ J)]
      (h : reductiveCommHopfAlgPropertyOver ℤ (.of ℤ (CommHopfAlgCat.quotient _ I))) :
      reductiveCommHopfAlgPropertyOver ℤ (.of ℤ (CommHopfAlgCat.quotient _ J)) := by
    subst hIJ
    exact h
  exact hquot (E.definingIdeal_map _) h

end TauCeti.DynkinType.ChevalleyDatum.ToralExtension
