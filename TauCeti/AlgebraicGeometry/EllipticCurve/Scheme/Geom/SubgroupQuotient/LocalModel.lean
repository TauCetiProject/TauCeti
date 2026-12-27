/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.One.LocalModel.Presentation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.SubgroupQuotient.Genus
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Weierstrass models of subgroup quotients over Noetherian local rings

The field-valued fibres of the quotient have genus one. Apply the general construction
from pole sections to the quotient with its distinguished section. The isomorphism in
`SubgroupQuotient.exists_iso_projModel_of_isLocalRing` is unpointed. Translation gives the
pointed atlas in `SubgroupQuotient.nonempty_pointedWeierstrassAtlas_of_isLocalRing`, so the
quotient can be used with `SubgroupQuotient.toEllipticCurveGeom` and its `j`-invariant.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {E : EllipticCurveGeom (Spec (.of R))} {I : E.carrier.IdealSheafData}
  (Q : E.SubgroupQuotient I) [IsNoetherianRing R]

/-- Over a Noetherian local ring the quotient is isomorphic over `Spec R` to the projective
model of an elliptic Weierstrass equation. This isomorphism need not carry the origin to
infinity. Use `WeierstrassCurve.exists_pointed_iso_projModel_of_iso` to arrange this. -/
theorem exists_iso_projModel_of_isLocalRing :
    ∃ (W : WeierstrassCurve R) (_ : W.IsElliptic) (e : Q.carrier ≅ W.projModel),
      e.hom ≫ W.projModelOver = Q.structureMap :=
  @exists_iso_projModel_of_isLocalRing_of_genus_eq_one R _ _ _
    Q.carrier ⟨Q.structureMap⟩
    Q.isProper_structureMap Q.smoothOfRelativeDimension_structureMap
    (inferInstanceAs (GeometricallyConnected Q.structureMap)) Q.zero Q.zero_structureMap
    (Q.fiberCohomologyFinrank_one_trivial_eq_one (IsLocalRing.closedPoint R))

/-- Over a Noetherian local ring the subgroup quotient has a pointed Weierstrass atlas
with origin the image of the original zero section. -/
theorem nonempty_pointedWeierstrassAtlas_of_isLocalRing :
    Nonempty (PointedWeierstrassAtlas Q.structureMap Q.zero) :=
  @nonempty_pointedWeierstrassAtlas_of_isLocalRing_of_genus_eq_one R _ _ _
    Q.carrier ⟨Q.structureMap⟩
    Q.isProper_structureMap Q.smoothOfRelativeDimension_structureMap
    (inferInstanceAs (GeometricallyConnected Q.structureMap)) Q.zero Q.zero_structureMap
    (Q.fiberCohomologyFinrank_one_trivial_eq_one (IsLocalRing.closedPoint R))

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.SubgroupQuotient
