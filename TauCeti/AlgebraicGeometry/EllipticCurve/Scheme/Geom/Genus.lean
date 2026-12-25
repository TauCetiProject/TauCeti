/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-!
# The genus of an elliptic curve over a field

An elliptic curve over a field is isomorphic to the projective model of an elliptic Weierstrass
curve, so its genus is one.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Section III.3.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {k : Type u} [Field k] (E : EllipticCurveGeom (Spec (.of k)))

/-- The underlying curve of an elliptic curve over a field has genus one. -/
theorem genus_eq_one :
    letI : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
    haveI : IsProper (E.carrier ↘ Spec (.of k)) := E.proper
    haveI : SmoothOfRelativeDimension 1 (E.carrier ↘ Spec (.of k)) := E.smooth
    haveI : GeometricallyConnected (E.carrier ↘ Spec (.of k)) :=
      inferInstanceAs (GeometricallyConnected E.structureMap)
    E.carrier.genus k = 1 := by
  let : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
  have hover : (E.carrier ↘ Spec (.of k)) = E.structureMap := rfl
  obtain ⟨W, _, e, he, -⟩ := E.exists_iso_toEllipticCurveGeom
  have : (W.toEllipticCurveGeomIso.inv ≫ e.hom).IsOver (Spec (.of k)) := ⟨by
    rw [hover, W.over_projModel, Category.assoc, he, ← W.toEllipticCurveGeomIso_hom_projModelOver,
      Iso.inv_hom_id_assoc]⟩
  exact (genus_eq_of_isIso k (W.toEllipticCurveGeomIso.inv ≫ e.hom)).symm.trans W.genus_projModel

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
