/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.EllipticCurve

/-!
# The quotient of an elliptic curve by a cyclic subgroup

A cyclic subgroup of order `N > 0` of an elliptic curve is a finite locally free subgroup scheme
killed by `N`, so it has a scheme quotient (`IsCyclicSubgroup.quotient`). The projection to any such
quotient has rank `N` (`SubgroupQuotient.finrank_π_of_isCyclicSubgroup`), and it is an isogeny of
degree `N` (`SubgroupQuotient.isogenyOfDegree_projectionHom`). If the quotient has a pointed
Weierstrass atlas, the projection is an isogeny of elliptic curves of degree `N`
(`SubgroupQuotient.isogenyOfDegree_ellipticProjectionHom`).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E : EllipticCurveGeom S} {I : E.carrier.IdealSheafData} {N : ℕ}

/-- A chosen scheme of orbits of a cyclic subgroup of positive order `N`: the quotient of a
finite locally free subgroup scheme killed by `N` (`quotientOfSubgroup`). -/
noncomputable def IsCyclicSubgroup.quotient [NeZero N] (h : E.IsCyclicSubgroup I N) :
    E.SubgroupQuotient I :=
  have := h.flat
  have := h.locallyOfFinitePresentation
  quotientOfSubgroup h.exists_grpObj_isMonHom h.subschemeι_comp_mulBy

namespace SubgroupQuotient

variable (Q : E.SubgroupQuotient I)

/-- The projection to the quotient by a cyclic subgroup of order `N` has rank `N`. -/
theorem finrank_π_of_isCyclicSubgroup (h : E.IsCyclicSubgroup I N) (y : Q.carrier) :
    Q.π.finrank y = N :=
  (Q.finrank_π y).trans (h.finrank_eq _)

/-- The projection to the quotient by a cyclic subgroup of order `N` is an isogeny of
degree `N`. -/
theorem isogenyOfDegree_projectionHom (h : E.IsCyclicSubgroup I N) :
    GroupScheme.IsogenyOfDegree Q.projectionHom.hom N where
  isIsogeny := Q.isIsogeny_projectionHom
  degree_eq s := (Q.degree_projectionHom s).trans (h.finrank_eq s)

/-- If the quotient by a cyclic subgroup of order `N` is an elliptic curve, the projection to it is
an isogeny of elliptic curves of degree `N`. -/
theorem isogenyOfDegree_ellipticProjectionHom (h : E.IsCyclicSubgroup I N)
    (a : Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero)) :
    GroupScheme.IsogenyOfDegree (Q.ellipticProjectionHom a).hom N where
  isIsogeny := (Q.isIsogeny_ellipticProjectionHom a).isIsogeny
  degree_eq s := (Q.degree_ellipticProjectionHom a s).trans (h.finrank_eq s)

end SubgroupQuotient

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
