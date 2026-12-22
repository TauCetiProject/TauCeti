/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Suzuki.Finite
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Suzuki.Transversal
import TauCeti.Algebra.Group.Subgroup.Finite

/-!
# Recognition of the presented group of `Suz`

The classification list carries the sporadic Suzuki group `Suz` as the group
`SporadicName.Suz.Group` defined by the transcribed presentation
`TauCeti.Sporadic.suzPresentation`, with seven involutions `a, …, g` as generators and
thirty-four relators. This file identifies that group with the permutation model
`TauCeti.Sporadic.Suz` on `1782` points, and computes the order of both:
`448345497600 = 2¹³ · 3⁷ · 5² · 7 · 11 · 13`.

Two bounds meet. The presented group is finite with at most `448345497600` elements
(`TauCeti.SporadicName.natCard_group_Suz_le`), a bound proved from the relators alone, and the
model has at least `448345497600` elements (`TauCeti.Sporadic.le_natCard_Suz`), a bound proved from
explicit words along a stabilizer chain. The canonical homomorphism
`TauCeti.Sporadic.Suz.presentationHom`, which sends the seven generators to seven involutions of
the `1782` points satisfying the relators, maps the presented group onto the model
(`TauCeti.Sporadic.Suz.range_presentationHom`). A surjection from a finite group onto a group with
at least as many elements is a bijection, so the homomorphism is an isomorphism onto the model,
and both groups have exactly `448345497600` elements.

Neither bound alone gives an order. In particular the order of the model is obtained here from
the presentation: the stabilizer chain bounds the model only from below, and it is the upper bound
for the presented group, carried across the surjection, that bounds it from above.

The six generating permutations of the model are taken from the `FiniteSimpleGroups` project
(see `TauCeti.Sporadic.Suz`), whose theorem `card_Suz` gives the order `448345497600` by an
argument on a graph on the `1782` points. That proof is not used: the order is derived here from
the two bounds above.

Simplicity is not proved here, neither for the model nor for the presented group.

## Main results

* `TauCeti.Sporadic.Suz.presentationEquiv`: recognition by the canonical presentation map.
* `TauCeti.Sporadic.card_Suz`: the permutation model has `448345497600` elements.
* `TauCeti.SporadicName.natCard_group_Suz`: the presented group has `448345497600` elements.

## References

* R. Lindenbergh, *Group Presentations Library*, version 1.0, record `GPLTable.Suz.1`,
  <https://doris.tudelft.nl/~rlindenbergh/GPL/gpl.g>, for the presentation.
* KitaKen1 (Kenta), *FiniteSimpleGroups*, `Suz` construction at commit
  `7f09e33a9ceef6b59ce03e34cd4f0558c763e325`,
  <https://github.com/KitaKen1/finite-simple-groups-lean>, for the permutation model.
* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `Suz`, <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Suz/>.
* J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker and R. A. Wilson, *Atlas of Finite
  Groups*, Oxford University Press (1985), `Suz`, for the order of the group.
-/

public section

namespace TauCeti.Sporadic

namespace Suz

/-- The transcribed presentation of `Suz` is isomorphic to the permutation model on `1782` points,
via the homomorphism sending its generators to `presentationImage`. -/
noncomputable def presentationEquiv : SporadicName.Suz.Group ≃* Suz :=
  presentationHom.mulEquivOfRangeEq range_presentationHom
    (SporadicName.natCard_group_Suz_le.trans le_natCard_Suz)

/-- The underlying permutation of the recognition equivalence is the canonical presentation
homomorphism. -/
@[simp]
theorem coe_presentationEquiv (g : SporadicName.Suz.Group) :
    (presentationEquiv g : Equiv.Perm (Fin 1782)) = presentationHom g :=
  presentationHom.coe_mulEquivOfRangeEq_apply _ _ g

end Suz

/-- **The permutation model of the Suzuki sporadic group has exactly `448345497600` elements.**
The upper bound comes from the presented group, through the recognition equivalence. -/
theorem card_Suz : Nat.card Suz = 448345497600 :=
  le_antisymm ((Nat.card_congr Suz.presentationEquiv.toEquiv).symm.trans_le
    SporadicName.natCard_group_Suz_le) le_natCard_Suz

end TauCeti.Sporadic

namespace TauCeti.SporadicName

/-- **The group defined by the transcribed presentation of `Suz` has exactly `448345497600`
elements.** -/
theorem natCard_group_Suz : Nat.card Suz.Group = 448345497600 :=
  (Nat.card_congr Sporadic.Suz.presentationEquiv.toEquiv).trans Sporadic.card_Suz

end TauCeti.SporadicName
