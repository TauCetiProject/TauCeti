/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.Curves.Genus.One
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Curves.Genus.Etale
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension

/-!
# Elliptic curves as finite étale images over fields

Over a perfect field, the image of the origin gives the target of a finite étale surjection
from an elliptic curve a pointed Weierstrass atlas.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

/-- Properness, smoothness of relative dimension one and geometric integrality descend from an
elliptic curve to its image under a finite étale surjection. -/
theorem isProper_and_smooth_and_geometricallyIntegral_of_finite_etale_cover {S Q : Scheme.{u}}
    (E : EllipticCurveGeom S) (q : E.carrier ⟶ Q) (π : Q ⟶ S) (hq : q ≫ π = E.structureMap)
    [IsFinite q] [Etale q] [Surjective q] :
    IsProper π ∧ SmoothOfRelativeDimension 1 π ∧ GeometricallyIntegral π := by
  have hproper : IsProper (q ≫ π) := hq ▸ E.proper
  have hdim : SmoothOfRelativeDimension 1 (q ≫ π) := hq ▸ E.smooth
  have : Smooth (q ≫ π) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (q ≫ π) := hq ▸ E.geometricallyIntegral_structureMap
  have : LocallyOfFinitePresentation π := .of_comp_isFinite_flat_surjective q π
  have : IsSeparated π := .of_comp_surjective q π
  have : Smooth π := .of_comp_surjective q π
  have := GeometricallyConnected.of_comp_surjective q π
  exact ⟨.of_comp_surjective q π, .of_comp_locallyQuasiFinite_flat_surjective q π, inferInstance⟩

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
  obtain ⟨W, _, e, he, -⟩ := E.exists_iso_toEllipticCurveGeom
  let i := W.toEllipticCurveGeomIso.symm ≪≫ e
  have : i.hom.IsOver (Spec (.of k)) := ⟨by
    change W.toEllipticCurveGeomIso.inv ≫ e.hom ≫ E.structureMap = W.projModelOver
    rw [he, ← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]⟩
  exact (genus_eq_of_isIso k i.hom).symm.trans W.genus_projModel

/-- Over a perfect field the image of the origin under a finite étale surjection gives the
target a pointed Weierstrass atlas. -/
theorem nonempty_pointedWeierstrassAtlas_of_finite_etale_cover [PerfectField k]
    {Q : Scheme.{u}} (q : E.carrier ⟶ Q) (π : Q ⟶ Spec (.of k))
    (hq : q ≫ π = E.structureMap) [IsFinite q] [Etale q] [Surjective q] :
    Nonempty (PointedWeierstrassAtlas π (E.zero ≫ q)) := by
  let : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
  let : Q.Over (Spec (.of k)) := ⟨π⟩
  have : q.IsOver (Spec (.of k)) := ⟨hq⟩
  have : IsProper (E.carrier ↘ Spec (.of k)) := E.proper
  have : SmoothOfRelativeDimension 1 (E.carrier ↘ Spec (.of k)) := E.smooth
  have : GeometricallyConnected (E.carrier ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected E.structureMap)
  obtain ⟨_, _, _⟩ : IsProper (Q ↘ Spec (.of k)) ∧ SmoothOfRelativeDimension 1 (Q ↘ Spec (.of k)) ∧
      GeometricallyIntegral (Q ↘ Spec (.of k)) :=
    E.isProper_and_smooth_and_geometricallyIntegral_of_finite_etale_cover q π hq
  exact nonempty_pointedWeierstrassAtlas_of_genus_eq_one k Q
    ((genus_eq_one_iff_of_etale k q).mp E.genus_eq_one) (E.zero ≫ q)
    (by change (E.zero ≫ q) ≫ π = _; simp [hq])

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
