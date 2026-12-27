/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Group
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.One
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Chart
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.AbelianScheme

/-!
# The quotient of an elliptic curve as an elliptic curve

Let `Q` be the quotient of an elliptic curve `E` over a scheme `S` by translations along a closed
subscheme `C`, pointed by the image of the origin of `E`. It is always an abelian scheme of relative
dimension one (`SubgroupQuotient.toAbelianScheme`). A pointed Weierstrass atlas on `Q` makes it an
elliptic curve `E/C` (`SubgroupQuotient.toEllipticCurveGeom`), with a `j`-invariant `j(E/C)`.
The results below assume only that an atlas exists.

* An atlas exists over every field (`SubgroupQuotient.nonempty_pointedWeierstrassAtlas_of_field`),
  and over any base if the projection is an isomorphism
  (`SubgroupQuotient.nonempty_pointedWeierstrassAtlas_of_isIso_π`). Atlases pull back to the
  quotient of every base change of `E`
  (`SubgroupQuotient.nonempty_pointedWeierstrassAtlas_of_isPullback`).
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

-- exposed so that morphisms to `Q.carrier` are morphisms to the elliptic curve by definition
/-- The quotient of an elliptic curve, pointed by the image of the origin, as an elliptic curve, if
it has a pointed Weierstrass atlas. -/
@[expose, simps]
def toEllipticCurveGeom (a : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero)) :
    EllipticCurveGeom S where
  carrier := Q.carrier
  structureMap := Q.structureMap
  zero := Q.zero
  localModel := a

/-! ### Existence of atlases -/

/-- If the projection is an isomorphism, for instance if the subgroup is trivial
(`isIso_π_of_subschemeι_comp_mulBy_one`), the quotient has a pointed Weierstrass atlas. -/
theorem nonempty_pointedWeierstrassAtlas_of_isIso_π [IsIso Q.π] :
    Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero) := by
  obtain ⟨A⟩ := E.localModel
  exact A.nonempty_of_isPullback (g := inv Q.π) (f := 𝟙 S) (.of_horiz_isIso ⟨by simp⟩)
    (by rw [Category.id_comp, IsIso.comp_inv_eq, Q.zero_π]) Q.zero_structureMap

/-- **Over a field, every quotient of an elliptic curve is an elliptic curve**: it has a pointed
Weierstrass atlas, because it is an abelian variety of dimension one. -/
theorem nonempty_pointedWeierstrassAtlas_of_field {k : Type u} [Field k]
    {E : EllipticCurveGeom (Spec (.of k))} {I : E.carrier.IdealSheafData}
    (Q : E.SubgroupQuotient I) : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero) := by
  have h : Q.toAbelianScheme.toAbelianVariety.dim = 1 := by
    let s : Spec (.of k) := IsLocalRing.closedPoint k
    rw [← AbelianVariety.relativeDimension_ofAbelianVariety _ s,
      AbelianScheme.ofAbelianVariety_toAbelianVariety, relativeDimension_toAbelianScheme]
    rfl
  have hz : Q.toAbelianScheme.toAbelianVariety.zeroSection = Q.zero := Q.toAbelianScheme_zeroSection
  rw [← hz]
  exact Q.toAbelianScheme.toAbelianVariety.nonempty_pointedWeierstrassAtlas_of_dim_eq_one h

/-! ### The quotient isogeny -/

section Isogeny

variable (a : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero))

/-- The group law of the quotient as an elliptic curve is the group law descended from `E`. -/
theorem grpObj_toEllipticCurveGeom : (Q.toEllipticCurveGeom a).grpObj = Q.toCommGrp.grp :=
  ((Q.toEllipticCurveGeom a).grpObj_eq_of_one_left_eq _ Q.toCommGrp_one_left).symm

/-- The quotient projection as a homomorphism of elliptic curves. -/
noncomputable def ellipticProjectionHom : E.toCommGrp ⟶ (Q.toEllipticCurveGeom a).toCommGrp :=
  homOfMapsZero Q.π Q.π_structureMap Q.zero_π

/-- The morphism of schemes underlying the projection homomorphism is the quotient projection. -/
@[simp]
theorem ellipticProjectionHom_left : (Q.ellipticProjectionHom a).hom.hom.hom.left = Q.π :=
  homOfMapsZero_hom_hom_hom_left _ _ _

/-- The subgroup is the scheme-theoretic kernel of the projection to the elliptic curve. -/
theorem isPullback_subschemeι_ellipticProjectionHom :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap)
      (Q.ellipticProjectionHom a).hom.hom.hom.left (Q.toEllipticCurveGeom a).zero := by
  rw [ellipticProjectionHom_left]
  exact Q.isPullback_subschemeι_π

/-- The quotient projection is an isogeny of elliptic curves. -/
instance isIsogeny_ellipticProjectionHom : IsIsogeny (Q.ellipticProjectionHom a) := by
  rw [isIsogeny_iff, ellipticProjectionHom_left]
  exact ⟨Q.isFinite, Q.flat, Q.surjective⟩

/-- The degree of the quotient isogeny at a point of the base is the rank of the subgroup scheme
there. -/
theorem degree_ellipticProjectionHom (s : S) :
    GroupScheme.degree (Q.ellipticProjectionHom a).hom s =
      (I.subschemeι ≫ E.structureMap).finrank s := by
  rw [GroupScheme.degree_eq_finrank]
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _
    (Q.isPullback_subschemeι_ellipticProjectionHom a) s).symm

end Isogeny

/-! ### The `j`-invariant -/

/-- The `j`-invariant of the quotient depends only on the subgroup, independently of the
quotient presentation and the pointed Weierstrass atlases. -/
theorem j_toEllipticCurveGeom_eq (Q' : E.SubgroupQuotient I)
    (a : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero))
    (a' : Nonempty (PointedWeierstrassAtlas Q'.structureMap Q'.zero)) :
    (Q.toEllipticCurveGeom a).j = (Q'.toEllipticCurveGeom a').j := by
  obtain ⟨e, he, _⟩ := Q.existsUnique_iso Q'
  have hs : e.hom ≫ Q'.structureMap = Q.structureMap := by
    apply (cancel_epi Q.π).mp
    rw [← Category.assoc, he, Q'.π_structureMap, Q.π_structureMap]
  have hz : Q.zero ≫ e.hom = Q'.zero := by
    rw [← Q.zero_π, Category.assoc, he, Q'.zero_π]
  exact j_eq_of_iso (E' := Q.toEllipticCurveGeom a) (E := Q'.toEllipticCurveGeom a') e hs hz

/-- If the projection is an isomorphism, for instance if the subgroup is trivial
(`isIso_π_of_subschemeι_comp_mulBy_one`), the quotient has the `j`-invariant of the original
curve. -/
theorem j_toEllipticCurveGeom_of_isIso_π [IsIso Q.π]
    (a : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero)) :
    (Q.toEllipticCurveGeom a).j = E.j :=
  let e : E.carrier ≅ Q.carrier := asIso Q.π
  (j_eq_of_iso (E := Q.toEllipticCurveGeom a) e Q.π_structureMap Q.zero_π).symm

section BaseChange

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {f : S' ⟶ S} {g : E'.carrier ⟶ E.carrier}
  (hg : IsPullback g E'.structureMap E.structureMap f) (h₀ : E'.zero ≫ g = f ≫ E.zero)
  (Q' : E'.SubgroupQuotient (I.comap g))

include hg h₀

/-- A pointed Weierstrass atlas on the quotient gives one on the quotient of every base change. -/
theorem nonempty_pointedWeierstrassAtlas_of_isPullback
    (a : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero)) :
    Nonempty (PointedWeierstrassAtlas Q'.structureMap Q'.zero) :=
  a.elim fun A ↦ A.nonempty_of_isPullback (Q.isPullback_baseChangeIso_hom_fst hg h₀ Q') (by simp)
    Q'.zero_structureMap

/-- **The `j`-invariant of the quotient commutes with base change.** If `E'` over `S'` is the base
change of `E` along `f : S' ⟶ S`, then `f` pulls back the `j`-invariant of the quotient of `E` by a
subgroup to that of the quotient of `E'` by the pulled-back subgroup. -/
theorem appTop_j_toEllipticCurveGeom (a : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero))
    (a' : Nonempty (PointedWeierstrassAtlas Q'.structureMap Q'.zero)) :
    f.appTop (Q.toEllipticCurveGeom a).j = (Q'.toEllipticCurveGeom a').j :=
  have hz : Q'.zero ≫ (Q.baseChangeIso hg h₀ Q').hom ≫ pullback.fst _ _ = f ≫ Q.zero := by simp
  appTop_j_of_isPullback (E := Q.toEllipticCurveGeom a) (E' := Q'.toEllipticCurveGeom a')
    (Q.isPullback_baseChangeIso_hom_fst hg h₀ Q') hz

end BaseChange

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
