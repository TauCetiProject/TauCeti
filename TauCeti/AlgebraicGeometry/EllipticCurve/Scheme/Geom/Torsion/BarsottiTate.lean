/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Tower
public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Basic

/-!
# The Barsotti–Tate group of an elliptic curve

For an elliptic curve `E` over a scheme `S` and a nonzero natural number `p`, the torsion
subgroups `E[p ^ v]` form a Barsotti–Tate group `E[p^∞]` of height `2` over `S`, with no
restriction on the residue characteristics of `S`.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.barsottiTate`: the Barsotti–Tate group `E[p^∞]`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.3.1 and Chapter 5.
* J. Tate, *`p`-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen,
  1966), Springer, 1967, §2.1.
-/

public section

open CategoryTheory AlgebraicGeometry
universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [NeZero p]

/-- **The Barsotti–Tate group `E[p^∞]` of an elliptic curve** `E` over `S`, of height `2`: its
levels are the torsion subgroups `E[p ^ v]`, finite locally free of rank `p ^ (2 * v)`. -/
@[expose]
noncomputable def barsottiTate : BarsottiTate S p 2 :=
  BarsottiTate.ofTorsion E.toCommGrp p 2 (E.finrank_torsionTower_obj_hom p)

/-- The levels of `E[p^∞]` have the torsion subgroups `E[p ^ v]` as underlying group objects. -/
theorem grpMk_barsottiTate_level (v : ℕ) :
    Grp.mk ((E.barsottiTate p).level v).toOver = GroupScheme.torsion E.toCommGrp ((p : ℤ) ^ v) :=
  BarsottiTate.grpMk_ofTorsion_level _ v

/-- The transitions of `E[p^∞]` are compatible with the inclusions of the torsion subgroups
into `E`. -/
@[reassoc, simp]
theorem barsottiTate_transition_hom_hom_hom_torsionι (v : ℕ) :
    ((E.barsottiTate p).transition v).hom.hom.hom ≫
        GroupScheme.torsionι E.toCommGrp ((p : ℤ) ^ (v + 1)) =
      GroupScheme.torsionι E.toCommGrp ((p : ℤ) ^ v) :=
  BarsottiTate.ofTorsion_transition_hom_hom_hom_torsionι _ v

/-- Every transition of `E[p^∞]` is a closed immersion. -/
instance isClosedImmersion_barsottiTate_transition_left (v : ℕ) :
    IsClosedImmersion ((E.barsottiTate p).transition v).hom.hom.hom.left :=
  E.isClosedImmersion_torsionTower_map_left (homOfLE (Nat.le_succ v))

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
