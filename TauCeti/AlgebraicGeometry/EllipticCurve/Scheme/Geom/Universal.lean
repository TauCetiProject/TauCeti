/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Hom

/-!
# The universal elliptic Weierstrass curve as a scheme

The universal elliptic Weierstrass curve over `ℤ[A₁,⋯,A₆][Δ⁻¹]`, in the copy
`WeierstrassCurve.Universal.ellipticCurveULift` over `ULift.{u} Universal.EllipticRing`, is an
elliptic curve over `Spec ℤ[A₁,⋯,A₆][Δ⁻¹]`. The projective model of an elliptic Weierstrass curve
`W` over a ring `B` is its base change along the morphism `Spec B ⟶ Spec ℤ[A₁,⋯,A₆][Δ⁻¹]` of the
classifying homomorphism `W.specializeElliptic`
(`WeierstrassCurve.exists_isPullback_ellipticCurveULift`). This is the base-change identity
`WeierstrassCurve.map_specializeElliptic_ulift` read on projective models.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace WeierstrassCurve

/-- The projective model of an elliptic Weierstrass curve `W` over `B` is the base change of the
universal elliptic curve `Universal.ellipticCurveULift` along the morphism of spectra of the
classifying homomorphism `W.specializeElliptic`. -/
theorem exists_isPullback_ellipticCurveULift {B : Type u} [CommRing B] (W : WeierstrassCurve B)
    [W.IsElliptic] :
    ∃ m : W.projModel ⟶ Universal.ellipticCurveULift.{u}.toEllipticCurveGeom.carrier,
      IsPullback m W.projModelOver Universal.ellipticCurveULift.toEllipticCurveGeom.structureMap
        (Spec.map (CommRingCat.ofHom (W.specializeElliptic.comp ULift.ringEquiv.toRingHom))) := by
  have hF : IsPullback (toEllipticCurveGeomIso Universal.ellipticCurveULift.{u}).inv
      Universal.ellipticCurveULift.projModelOver
      Universal.ellipticCurveULift.toEllipticCurveGeom.structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Iso.inv_comp_eq, Category.comp_id, toEllipticCurveGeomIso_hom_projModelOver]⟩
  exact ⟨_, by simpa only [Category.comp_id] using (isPullback_projModelHom _ 1
    (by rw [one_smul, map_specializeElliptic_ulift])).paste_horiz hF⟩

end WeierstrassCurve
