/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.EtaleImage.Field

/-!
# Genus of field-valued fibres of finite étale images of elliptic curves

Let `q : E ⟶ Q` be a finite étale surjection from an elliptic curve over a scheme `S`, where `Q` is
any scheme over `S`. Every fibre of `Q` over a field-valued point of `S` then has one-dimensional
`H¹` of the structure sheaf
(`EllipticCurveGeom.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover`). In
particular, with `q` the identity, every field-valued fibre of an elliptic curve has genus one
(`EllipticCurveGeom.finrank_cohomology_one_trivial_eq_one_of_isPullback`), and so does its fibre
over the residue field of a point (`EllipticCurveGeom.finrank_cohomology_one_trivial_fiber`). The
proof changes base to the point and applies the case of a field there
(`EllipticCurveGeom.exists_genus_eq_one_of_finite_etale_cover`). No section of `Q` is involved;
`EtaleImage/Field.lean` also gives a Weierstrass model over a field, with the image of the origin
as its origin.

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
  obtain ⟨_, _, _, hg⟩ := A.exists_genus_eq_one_of_finite_etale_cover q' (H.lift_snd _ _ _)
  simpa only [Scheme.genus_def] using hg

/-- Every fibre `Y` of an elliptic curve over a field-valued point of the base has genus one: its
first structure-sheaf cohomology is one-dimensional. -/
theorem finrank_cohomology_one_trivial_eq_one_of_isPullback {S : Scheme.{u}}
    (E : EllipticCurveGeom S) (k : Type u) [Field k] (x : Spec (.of k) ⟶ S) {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {g : Y ⟶ E.carrier}
    (H : IsPullback g (Y ↘ Spec (.of k)) E.structureMap x) :
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) = 1 :=
  E.finrank_cohomology_one_trivial_eq_one_of_isPullback_finite_etale_cover (𝟙 _) E.structureMap
    (Category.id_comp _) k x H

/-- The fibre of an elliptic curve over the residue field of a point of the base has genus one. -/
theorem finrank_cohomology_one_trivial_fiber {S : Scheme.{u}} (E : EllipticCurveGeom S) (s : S) :
    letI := E.structureMap.fiberOverSpecResidueField s
    Module.finrank (S.residueField s)
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (E.structureMap.fiber s)).obj 1) = 1 :=
  letI := E.structureMap.fiberOverSpecResidueField s
  E.finrank_cohomology_one_trivial_eq_one_of_isPullback _ _
    (IsPullback.of_hasPullback E.structureMap (S.fromSpecResidueField s))

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
