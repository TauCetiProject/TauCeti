/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.Etale
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Genus
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.SmoothDescent

/-!
# Genus of field-valued fibres of finite étale images of elliptic curves

Let `q : E ⟶ Q` be a finite étale surjection from an elliptic curve over a scheme `S`, where `Q` is
any scheme over `S`. Every fibre of `Q` over a field-valued point of `S` then has one-dimensional
`H¹` of the structure sheaf
(`EllipticCurveGeom.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover`). The
proof changes base to the point and applies the unramified genus formula there. No section of `Q` is
involved; `EtaleImage/Field.lean` treats the case where `S` is a field and gives a Weierstrass model
with the image of the origin as its origin.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.4.12 and its proof (the quotient of an elliptic curve by a finite subgroup).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-- Let `q : E ⟶ Q` be a finite étale surjection over `S` from an elliptic curve. Every fibre `Y` of
`Q` over a field-valued point of `S` has genus one: its first structure-sheaf cohomology is
one-dimensional. -/
theorem finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover {S Q : Scheme.{u}}
    (E : EllipticCurveGeom S) (q : E.carrier ⟶ Q) (π : Q ⟶ S)
    (hq : q ≫ π = E.structureMap) [Etale q] [IsFinite q] [Surjective q]
    (k : Type u) [Field k] (x : Spec (.of k) ⟶ S) {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {g : Y ⟶ Q} (H : IsPullback g (Y ↘ Spec (.of k)) π x) :
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1 := by
  let A := E.baseChange x
  let a := (E.baseChangeIso x).hom ≫ pullback.fst _ _
  have hA : IsPullback a A.structureMap E.structureMap x := E.isPullback_baseChange x
  have hA' : IsPullback a A.structureMap (q ≫ π) x := hq ▸ hA
  let q' := H.lift (a ≫ q) A.structureMap (by rw [Category.assoc]; exact hA'.w)
  have hq' : IsPullback a q' q g := IsPullback.of_bot' hA' H
  have : Etale q' := MorphismProperty.of_isPullback (P := @Etale) hq' inferInstance
  have : IsFinite q' := MorphismProperty.of_isPullback (P := @IsFinite) hq' inferInstance
  have : Surjective q' := MorphismProperty.of_isPullback (P := @Surjective) hq' inferInstance
  let : A.carrier.Over (Spec (.of k)) := ⟨A.structureMap⟩
  have : q'.IsOver (Spec (.of k)) := ⟨H.lift_snd _ _ _⟩
  have : IsProper (A.carrier ↘ Spec (.of k)) := A.proper
  have : SmoothOfRelativeDimension 1 (A.carrier ↘ Spec (.of k)) := A.smooth
  have : GeometricallyConnected (A.carrier ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected A.structureMap)
  have : IsProper (q' ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : SmoothOfRelativeDimension 1 (q' ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : GeometricallyConnected (q' ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  obtain ⟨_, _, _⟩ :=
    isProper_and_smoothOfRelativeDimension_and_geometricallyIntegral_of_comp_finite_flat
      (d := 1) q' (Y ↘ Spec (.of k))
  simpa only [Scheme.genus_def] using (genus_eq_one_iff_of_etale k q').mp A.genus_eq_one

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
