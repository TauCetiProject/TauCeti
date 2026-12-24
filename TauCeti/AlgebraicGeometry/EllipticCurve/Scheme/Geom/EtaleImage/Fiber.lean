/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.EtaleImage.Field
import TauCeti.AlgebraicGeometry.Curves.Genus.Etale
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic

/-!
# Genus of field-valued fibres of finite étale images of elliptic curves
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-- Every field-valued fibre of a finite étale surjective image of an elliptic curve has
genus one. The field need not be perfect. -/
theorem finrank_cohomology_one_of_isPullback_finite_etale_cover {S Q : Scheme.{u}}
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
  have hcomp : q' ≫ (Y ↘ Spec (.of k)) = A.structureMap := H.lift_snd _ _ _
  have : q'.IsOver (Spec (.of k)) := ⟨hcomp⟩
  have : IsProper (A.carrier ↘ Spec (.of k)) := A.proper
  have : SmoothOfRelativeDimension 1 (A.carrier ↘ Spec (.of k)) := A.smooth
  have : GeometricallyConnected (A.carrier ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected A.structureMap)
  obtain ⟨_, _, _⟩ :=
    A.isProper_and_smooth_and_geometricallyIntegral_of_finite_etale_cover q' _ hcomp
  simpa only [Scheme.genus_def] using (genus_eq_one_iff_of_etale k q').mp A.genus_eq_one

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
