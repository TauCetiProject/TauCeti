/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Genus.Etale
import TauCeti.AlgebraicGeometry.Curves.Genus.One.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Genus
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.SmoothDescent

/-!
# Elliptic curves as finite étale images over fields

Let `q : E ⟶ Q` be a finite étale surjection over a field from an elliptic curve `E`. Then `Q` is a
smooth proper geometrically connected curve of genus one
(`EllipticCurveGeom.exists_genus_eq_one_of_finite_etale_cover`), and `Q`, pointed by the image of
the origin, is an elliptic curve
(`EllipticCurveGeom.nonempty_pointedWeierstrassAtlas_of_finite_etale_cover`).

Properness, smoothness and geometric integrality descend from `E` to `Q`, as they do over any base
scheme (`TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.SmoothDescent`). An elliptic curve has
genus one (`EllipticCurveGeom.genus_eq_one`), so `Q` has genus one by the unramified genus formula,
and a curve of genus one with a rational point has a Weierstrass model.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.4.12 and its proof (the quotient of an elliptic curve by a finite subgroup).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

universe u

variable {k : Type u} [Field k] (E : EllipticCurveGeom (Spec (.of k)))

/-- The target of a finite étale surjection `q` from an elliptic curve over a field is a smooth
proper geometrically connected curve of genus one. -/
theorem exists_genus_eq_one_of_finite_etale_cover {Q : Scheme.{u}} [Q.Over (Spec (.of k))]
    (q : E.carrier ⟶ Q) (hq : q ≫ (Q ↘ Spec (.of k)) = E.structureMap)
    [IsFinite q] [Etale q] [Surjective q] :
    ∃ (_ : IsProper (Q ↘ Spec (.of k))) (_ : SmoothOfRelativeDimension 1 (Q ↘ Spec (.of k)))
      (_ : GeometricallyConnected (Q ↘ Spec (.of k))), Q.genus k = 1 := by
  let : E.carrier.Over (Spec (.of k)) := ⟨E.structureMap⟩
  have : q.IsOver (Spec (.of k)) := ⟨hq⟩
  have : IsProper (E.carrier ↘ Spec (.of k)) := E.proper
  have : SmoothOfRelativeDimension 1 (E.carrier ↘ Spec (.of k)) := E.smooth
  have : GeometricallyConnected (E.carrier ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyConnected E.structureMap)
  have : IsProper (q ≫ Q ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : SmoothOfRelativeDimension 1 (q ≫ Q ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : GeometricallyConnected (q ≫ Q ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  obtain ⟨_, _, _⟩ :=
    isProper_smoothOfRelativeDimension_geometricallyIntegral_of_comp_isFinite_flat_surjective
      (d := 1) q (Q ↘ Spec (.of k))
  exact ⟨inferInstance, inferInstance, inferInstance,
    (genus_eq_one_iff_of_etale k q).mp E.genus_eq_one⟩

/-- The target of a finite étale surjection `q` from an elliptic curve over a field has a pointed
Weierstrass atlas whose origin is the image of the origin: it is an elliptic curve. -/
theorem nonempty_pointedWeierstrassAtlas_of_finite_etale_cover
    {Q : Scheme.{u}} (q : E.carrier ⟶ Q) (π : Q ⟶ Spec (.of k))
    (hq : q ≫ π = E.structureMap) [IsFinite q] [Etale q] [Surjective q] :
    Nonempty (PointedWeierstrassAtlas π (E.zero ≫ q)) := by
  let : Q.Over (Spec (.of k)) := ⟨π⟩
  have hπ : (Q ↘ Spec (.of k)) = π := rfl
  obtain ⟨_, _, _, hg⟩ := E.exists_genus_eq_one_of_finite_etale_cover q (hπ ▸ hq)
  rw [← hπ]
  exact nonempty_pointedWeierstrassAtlas_of_genus_eq_one k Q hg (E.zero ≫ q) (by simp [hπ, hq])

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
