/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.CommGrp
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Tower
public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Hom

/-!
# The Barsotti–Tate group of an elliptic curve

For an elliptic curve `E` over a scheme `S` and a nonzero natural number `p`, the torsion
subgroups `E[p ^ v]` form a Barsotti–Tate group `E[p^∞]` of height `2` over `S`, with no
restriction on the residue characteristics of `S`. Homomorphisms of elliptic curves restrict to
homomorphisms of these Barsotti–Tate groups, and formation of `E[p^∞]` commutes with base change.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.barsottiTate`: the Barsotti–Tate group `E[p^∞]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.barsottiTateMap`: the homomorphism
  `E[p^∞] ⟶ E'[p^∞]` induced by a homomorphism `E ⟶ E'`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.barsottiTateBaseChangeIso`: the base change of
  `E[p^∞]` is the Barsotti–Tate group of the base change of `E`.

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
@[simp]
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

section Map

variable {E} {E' E'' : EllipticCurveGeom S}

/-- **The homomorphism `E[p^∞] ⟶ E'[p^∞]`** induced by a homomorphism `f : E ⟶ E'` of elliptic
curves, given on the levels by the restrictions `E[p ^ v] ⟶ E'[p ^ v]` of `f`. -/
noncomputable def barsottiTateMap (f : E.toCommGrp ⟶ E'.toCommGrp) :
    E.barsottiTate p ⟶ E'.barsottiTate p :=
  BarsottiTate.ofTorsionMap _ _ f

/-- The homomorphism `E[p^∞] ⟶ E'[p^∞]` is an instance of the construction for commutative group
schemes. -/
theorem barsottiTateMap_eq_ofTorsionMap (f : E.toCommGrp ⟶ E'.toCommGrp) :
    barsottiTateMap p f = BarsottiTate.ofTorsionMap (E.finrank_torsionTower_obj_hom p)
      (E'.finrank_torsionTower_obj_hom p) f :=
  (rfl)

/-- On the level `v`, the homomorphism `E[p^∞] ⟶ E'[p^∞]` induced by `f` is the restriction
`E[p ^ v] ⟶ E'[p ^ v]` of `f`. -/
@[simp]
theorem barsottiTateMap_level_hom_hom_hom (f : E.toCommGrp ⟶ E'.toCommGrp) (v : ℕ) :
    ((barsottiTateMap p f).level v).hom.hom.hom = GroupScheme.torsionMap f ((p : ℤ) ^ v) :=
  BarsottiTate.ofTorsionMap_level_hom_hom_hom _ _ f v

variable (E) in
/-- The identity of `E` induces the identity of `E[p^∞]`. -/
@[simp]
theorem barsottiTateMap_id : barsottiTateMap p (𝟙 E.toCommGrp) = 𝟙 (E.barsottiTate p) :=
  BarsottiTate.ofTorsionMap_id _

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
@[reassoc, simp]
theorem barsottiTateMap_comp (f : E.toCommGrp ⟶ E'.toCommGrp) (g : E'.toCommGrp ⟶ E''.toCommGrp) :
    barsottiTateMap p (f ≫ g) = barsottiTateMap p f ≫ barsottiTateMap p g :=
  BarsottiTate.ofTorsionMap_comp _ _ _ f g

end Map

section BaseChange

variable {T : Scheme.{u}} (s : T ⟶ S)

/-- **Formation of `E[p^∞]` commutes with base change**: the base change of `E[p^∞]` along
`s : T ⟶ S` is the Barsotti–Tate group of the base change of `E`. -/
noncomputable def barsottiTateBaseChangeIso :
    (E.barsottiTate p).baseChange s ≅ (E.baseChange s).barsottiTate p :=
  BarsottiTate.ofTorsionBaseChangeIso _ s _ (E.baseChangeCommGrpIso s).symm

/-- The base-change comparison for `E[p^∞]` is an instance of the one for commutative group
schemes. -/
theorem barsottiTateBaseChangeIso_eq_ofTorsionBaseChangeIso :
    E.barsottiTateBaseChangeIso p s =
      BarsottiTate.ofTorsionBaseChangeIso (E.finrank_torsionTower_obj_hom p) s
        ((E.baseChange s).finrank_torsionTower_obj_hom p) (E.baseChangeCommGrpIso s).symm :=
  (rfl)

/-- The base-change comparison for `E[p^∞]` is compatible with the inclusions of the torsion
subgroups into `E` and into its base change. -/
@[reassoc, simp]
theorem barsottiTateBaseChangeIso_hom_level_torsionι (v : ℕ) :
    ((E.barsottiTateBaseChangeIso p s).hom.level v).hom.hom.hom ≫
        GroupScheme.torsionι (E.baseChange s).toCommGrp ((p : ℤ) ^ v) =
      (eqToHom (((E.barsottiTate p).level v).grpMk_baseChange s)).hom.hom ≫
        (Over.pullback s).map (GroupScheme.torsionι E.toCommGrp ((p : ℤ) ^ v)) ≫
          (E.baseChangeCommGrpIso s).inv.hom.hom.hom :=
  BarsottiTate.ofTorsionBaseChangeIso_hom_level_torsionι _ s _ _ v

/-- **The comparison of `E[p^∞]` with its base changes is natural in `E`**: the base change of the
homomorphism induced by `f : E ⟶ E'` is the homomorphism induced by the base change of `f`. -/
@[reassoc]
theorem barsottiTateBaseChangeIso_hom_naturality {E' : EllipticCurveGeom S}
    (f : E.toCommGrp ⟶ E'.toCommGrp) :
    BarsottiTate.Hom.baseChange (barsottiTateMap p f) s ≫ (E'.barsottiTateBaseChangeIso p s).hom =
      (E.barsottiTateBaseChangeIso p s).hom ≫
        barsottiTateMap p ((E.baseChangeCommGrpIso s).hom ≫ (Over.pullback s).mapCommGrp.map f ≫
          (E'.baseChangeCommGrpIso s).inv) :=
  BarsottiTate.ofTorsionBaseChangeIso_hom_naturality _ _ s _ _
    (E.baseChangeCommGrpIso s).symm (E'.baseChangeCommGrpIso s).symm f

end BaseChange

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
