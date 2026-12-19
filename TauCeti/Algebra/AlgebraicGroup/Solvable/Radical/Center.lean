/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Connected
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Reductive
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# The radical as the reduced connected center of a reductive group

Over a perfect field, in every characteristic, the solvable radical `R(G)` of a reductive affine
group `G` is its reduced connected center `Z(G)°_red`, the identity component of the reduced
center. With `TauCeti.reductiveCommHopfAlgProperty.torus_solvableRadical`, this shows that the
reduced connected center of a reductive group is a torus. The field need not be algebraically
closed, so the group need not be split and the torus `R(G)` need not be split either.

For every finite-type affine group the reduced connected center is a smooth connected central
closed subgroup, hence a connected normal smooth solvable one, and lies in the radical. For a
reductive group the radical is a central torus, so it is one of the smooth connected central
closed subgroups among which the reduced connected center is the greatest.

The reduction cannot be dropped in positive characteristic: the center `μ_p` of `SL_p` in
characteristic `p` is connected and not reduced, while the radical of `SL_p` is trivial. In
characteristic zero the center is smooth, and the radical is the identity component of the
scheme-theoretic center.

Perfectness of the field enters only through the reduced connected center: over a perfect field
the reduction of the center is a closed subgroup, and it is smooth. The radical itself, and the
facts that it is a central torus, are available over every field.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.
    solvableRadicalDefiningIdeal_le_reducedConnectedCenterDefiningIdeal`:
  the reduced connected center of a finite-type affine group lies in its solvable radical.
* `TauCeti.reductiveCommHopfAlgProperty.
    solvableRadicalDefiningIdeal_eq_reducedConnectedCenterDefiningIdeal`:
  over a perfect field, the solvable radical of a reductive group is its reduced connected
  center.
* `TauCeti.reductiveCommHopfAlgProperty.
    solvableRadicalDefiningIdeal_eq_identityComponent_centerDefiningIdeal`:
  over a field of characteristic zero, it is the identity component of the center.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.62 and §19.a.
* A. Borel, *Linear Algebraic Groups*, §§14.2 and 14.10.
-/

public section

namespace TauCeti

universe u

noncomputable section

variable {k : Type u} [Field k]

namespace FiniteTypeCommHopfAlgCat

/-- Over a perfect field, the reduced connected center of a finite-type affine group lies in its
solvable radical. The inequality is reversed on defining ideals. No hypothesis on the group is
needed: the reduced connected center is smooth, connected and central, hence a connected normal
smooth solvable closed subgroup. -/
theorem solvableRadicalDefiningIdeal_le_reducedConnectedCenterDefiningIdeal [PerfectField k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) :
    solvableRadicalDefiningIdeal G ≤ reducedConnectedCenterDefiningIdeal G :=
  solvableRadicalDefiningIdeal_le G _
    ((isCentral_reducedConnectedCenterDefiningIdeal G).isSolvableRadicalCandidate
      (geometricallyConnected_reducedConnectedCenter G) (smooth_reducedConnectedCenter G))

end FiniteTypeCommHopfAlgCat

namespace reductiveCommHopfAlgProperty

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The radical of a reductive group is its reduced connected center.** Over a perfect field,
in every characteristic, the solvable radical of a reductive affine group is the identity
component of its reduced center. -/
theorem solvableRadicalDefiningIdeal_eq_reducedConnectedCenterDefiningIdeal [PerfectField k]
    (hH : reductiveCommHopfAlgProperty k H) :
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H =
      FiniteTypeCommHopfAlgCat.reducedConnectedCenterDefiningIdeal H := by
  have hR := FiniteTypeCommHopfAlgCat.isSolvableRadicalCandidate_solvableRadicalDefiningIdeal H
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H
      (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H)) := hR.smooth
  let _ : IsReduced (FiniteTypeCommHopfAlgCat.quotient H
      (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H)) := isReduced_of_smooth k _
  exact le_antisymm
    (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le_reducedConnectedCenterDefiningIdeal H)
    (FiniteTypeCommHopfAlgCat.reducedConnectedCenterDefiningIdeal_le_of_isCentral H
      hH.isCentral_solvableRadicalDefiningIdeal hR.geometricallyConnected)

/-- Over a field of characteristic zero, the solvable radical of a reductive affine group is the
identity component of its scheme-theoretic center. The center is smooth in characteristic zero,
so it is its own reduction. -/
theorem solvableRadicalDefiningIdeal_eq_identityComponent_centerDefiningIdeal [CharZero k]
    (hH : reductiveCommHopfAlgProperty k H) :
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H =
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj).identityComponent := by
  let C := TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj
  let _ : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H C) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_of_charZero k
        (FiniteTypeCommHopfAlgCat.quotient H C).obj)
  let _ : IsReduced (TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj) :=
    isReduced_of_smooth k (FiniteTypeCommHopfAlgCat.quotient H C)
  rw [hH.solvableRadicalDefiningIdeal_eq_reducedConnectedCenterDefiningIdeal,
    FiniteTypeCommHopfAlgCat.reducedConnectedCenterDefiningIdeal_eq_identityComponent,
    H.obj.reducedCenterDefiningIdeal_eq_centerDefiningIdeal]

end reductiveCommHopfAlgProperty

end

end TauCeti
