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
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass

/-!
# The genus of an elliptic curve

An elliptic curve over a field is isomorphic to the projective model of an elliptic Weierstrass
curve, so its genus is one (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.genus_eq_one`).

For an elliptic curve over any scheme `S`, every fibre over a field-valued point of `S` is the
base change of the curve to that point, so it also has one-dimensional `H¹` of the structure sheaf
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.finrank_cohomology_one_trivial_eq_one_of_isPullback`),
and so does the fibre over the residue field of a point
(`TauCeti.AlgebraicGeometry.EllipticCurveGeom.finrank_cohomology_one_trivial_fiber`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Section III.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section Field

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

end Field

/-- Every fibre `Y` of an elliptic curve over a field-valued point of the base has genus one: its
first structure-sheaf cohomology is one-dimensional. -/
theorem finrank_cohomology_one_trivial_eq_one_of_isPullback {S : Scheme.{u}}
    (E : EllipticCurveGeom S) (k : Type u) [Field k] (x : Spec (.of k) ⟶ S) {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {g : Y ⟶ E.carrier}
    (H : IsPullback g (Y ↘ Spec (.of k)) E.structureMap x) :
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1 := by
  -- `Y` is isomorphic over `k` to the base change of `E` to `k`, which has genus one.
  let A := E.baseChange x
  let : A.carrier.Over (Spec (.of k)) := ⟨A.structureMap⟩
  let e := (E.isPullback_baseChange x).isoIsPullback _ _ H
  have : e.hom.IsOver (Spec (.of k)) := ⟨(E.isPullback_baseChange x).isoIsPullback_hom_snd _ _ H⟩
  rw [← e.hom.finrank_cohomology_trivial_of_isIso k 1]
  simpa only [Scheme.genus_def] using A.genus_eq_one

/-- The fibre of an elliptic curve over the residue field of a point of the base has genus one. -/
theorem finrank_cohomology_one_trivial_fiber {S : Scheme.{u}} (E : EllipticCurveGeom S) (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    Module.finrank (S.residueField s)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (E.structureMap.fiber s)).obj 1) = 1 :=
  letI := E.structureMap.fiberOverSpecResidueField s
  E.finrank_cohomology_one_trivial_eq_one_of_isPullback _ _
    (IsPullback.of_hasPullback E.structureMap (S.fromSpecResidueField s))

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
