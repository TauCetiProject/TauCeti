/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Group
import TauCeti.AlgebraicGeometry.AbelianScheme.DimensionOne
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.AbelianScheme

/-!
# The quotient of an elliptic curve as an elliptic curve

Let `Q` be the quotient of an elliptic curve `E` over a scheme `S` by translations along a closed
subscheme `C`. With the image of the origin of `E` as zero section, the quotient is an abelian
scheme of relative dimension one (`SubgroupQuotient.toAbelianScheme`). Hence it has a pointed
Weierstrass atlas over `S`, making it an elliptic curve `E/C`
(`SubgroupQuotient.toEllipticCurveGeom`). This applies in particular to the quotient by a
cyclic subgroup, without any assumption on the residue characteristics of the base.

* The group law of the elliptic curve `E/C` is the one descended from `E`
  (`SubgroupQuotient.grpObj_toEllipticCurveGeom`). The projection `E ⟶ E/C` is an isogeny of
  elliptic curves (`SubgroupQuotient.isIsogeny_ellipticProjectionHom`) with scheme-theoretic
  kernel `C`
  (`SubgroupQuotient.isPullback_subschemeι_ellipticProjectionHom`), and its degree at a point of the
  base is the rank of `C` there (`SubgroupQuotient.degree_ellipticProjectionHom`).
* The `j`-invariant of `E/C` is independent of the quotient presentation
  (`SubgroupQuotient.j_toEllipticCurveGeom_eq`) and commutes with every base change
  (`SubgroupQuotient.appTop_j_toEllipticCurveGeom`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2 and 2.5.1.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.4.12 (the quotient of an elliptic curve by a finite subgroup).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I)

/-- Every scheme quotient by a subgroup admits a pointed Weierstrass atlas, with the
image of the zero section as origin. -/
theorem nonempty_pointedWeierstrassAtlas :
    Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero) := by
  rw [← Q.toAbelianScheme_zeroSection]
  exact Q.toAbelianScheme.nonempty_pointedWeierstrassAtlas_of_relativeDimension_eq_one
    Q.relativeDimension_toAbelianScheme

-- exposed so that morphisms to `Q.carrier` are morphisms to the elliptic curve by definition
/-- The scheme quotient of an elliptic curve by a subgroup, as an elliptic curve over the same
base, with the image of the origin as its zero section. -/
@[expose, simps]
def toEllipticCurveGeom : EllipticCurveGeom S where
  carrier := Q.carrier
  structureMap := Q.structureMap
  zero := Q.zero
  localModel := Q.nonempty_pointedWeierstrassAtlas

/-! ### The quotient isogeny -/

/-- The group law of the quotient as an elliptic curve is the group law descended from `E`. -/
theorem grpObj_toEllipticCurveGeom : Q.toEllipticCurveGeom.grpObj = Q.toCommGrp.grp :=
  (Q.toEllipticCurveGeom.grpObj_eq_of_one_left_eq _ Q.toCommGrp_one_left).symm

/-- The quotient projection as a homomorphism of elliptic curves. -/
noncomputable def ellipticProjectionHom : E.toCommGrp ⟶ Q.toEllipticCurveGeom.toCommGrp :=
  homOfMapsZero Q.π Q.π_structureMap Q.zero_π

/-- The morphism of schemes underlying the projection homomorphism is the quotient projection. -/
@[simp]
theorem ellipticProjectionHom_left : Q.ellipticProjectionHom.hom.hom.hom.left = Q.π :=
  homOfMapsZero_hom_hom_hom_left _ _ _

/-- The subgroup is the scheme-theoretic kernel of the projection to the elliptic curve. -/
theorem isPullback_subschemeι_ellipticProjectionHom :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap)
      Q.ellipticProjectionHom.hom.hom.hom.left Q.toEllipticCurveGeom.zero := by
  rw [ellipticProjectionHom_left]
  exact Q.isPullback_subschemeι_π

/-- The quotient projection is an isogeny of elliptic curves. -/
instance isIsogeny_ellipticProjectionHom : IsIsogeny Q.ellipticProjectionHom := by
  rw [isIsogeny_iff, ellipticProjectionHom_left]
  exact ⟨Q.isFinite, Q.flat, Q.surjective⟩

/-- The degree of the quotient isogeny at a point of the base is the rank of the subgroup scheme
there. -/
theorem degree_ellipticProjectionHom (s : S) :
    GroupScheme.degree Q.ellipticProjectionHom.hom s =
      (I.subschemeι ≫ E.structureMap).finrank s := by
  rw [GroupScheme.degree_eq_finrank]
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _
    Q.isPullback_subschemeι_ellipticProjectionHom s).symm

/-- A subgroup of constant rank `N` gives an isogeny of elliptic curves of degree `N`. -/
theorem isogenyOfDegree_ellipticProjectionHom {N : ℕ}
    (h : ∀ s, (I.subschemeι ≫ E.structureMap).finrank s = N) :
    GroupScheme.IsogenyOfDegree Q.ellipticProjectionHom.hom N where
  isIsogeny := Q.isIsogeny_ellipticProjectionHom.isIsogeny
  degree_eq s := (Q.degree_ellipticProjectionHom s).trans (h s)

/-! ### The `j`-invariant -/

/-- The `j`-invariant of the quotient depends only on the subgroup, independently of the
quotient presentation. -/
theorem j_toEllipticCurveGeom_eq (Q' : E.SubgroupQuotient I) :
    Q.toEllipticCurveGeom.j = Q'.toEllipticCurveGeom.j := by
  obtain ⟨e, he, _⟩ := Q.existsUnique_iso Q'
  have hs : e.hom ≫ Q'.structureMap = Q.structureMap := by
    apply (cancel_epi Q.π).mp
    rw [← Category.assoc, he, Q'.π_structureMap, Q.π_structureMap]
  have hz : Q.zero ≫ e.hom = Q'.zero := by
    rw [← Q.zero_π, Category.assoc, he, Q'.zero_π]
  exact j_eq_of_iso (E' := Q.toEllipticCurveGeom) (E := Q'.toEllipticCurveGeom) e hs hz

/-- If the projection is an isomorphism, for instance if the subgroup is trivial
(`isIso_π_of_subschemeι_comp_mulBy_one`), the quotient has the `j`-invariant of the original
curve. -/
@[simp]
theorem j_toEllipticCurveGeom_of_isIso_π [IsIso Q.π] :
    Q.toEllipticCurveGeom.j = E.j :=
  let e : E.carrier ≅ Q.carrier := asIso Q.π
  (j_eq_of_iso (E := Q.toEllipticCurveGeom) e Q.π_structureMap Q.zero_π).symm

section BaseChange

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {f : S' ⟶ S} {g : E'.carrier ⟶ E.carrier}
  (hg : IsPullback g E'.structureMap E.structureMap f) (h₀ : E'.zero ≫ g = f ≫ E.zero)
  (Q' : E'.SubgroupQuotient (I.comap g))

include hg h₀

/-- **The `j`-invariant of the quotient commutes with base change.** If `E'` over `S'` is the base
change of `E` along `f : S' ⟶ S`, then `f` pulls back the `j`-invariant of the quotient of `E` by a
subgroup to that of the quotient of `E'` by the pulled-back subgroup. -/
theorem appTop_j_toEllipticCurveGeom :
    f.appTop Q.toEllipticCurveGeom.j = Q'.toEllipticCurveGeom.j :=
  have hz : Q'.zero ≫ (Q.baseChangeIso hg h₀ Q').hom ≫ pullback.fst _ _ = f ≫ Q.zero := by simp
  appTop_j_of_isPullback (E := Q.toEllipticCurveGeom) (E' := Q'.toEllipticCurveGeom)
    (Q.isPullback_baseChangeIso_hom_fst hg h₀ Q') hz

end BaseChange

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
