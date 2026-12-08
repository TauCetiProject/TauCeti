/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange

/-!
# The abelian scheme of an elliptic Weierstrass curve

Let `W` be an elliptic Weierstrass curve over a commutative ring `R`, that is, one whose
discriminant is a unit of `R`. Its projective model `projModel W ⟶ Spec R` is proper
(`WeierstrassCurve.isProper_projModelOver`), smooth (`WeierstrassCurve.smooth_projModelOver`),
geometrically integral (`WeierstrassCurve.geometricallyIntegral_projModelOver`) and a group
scheme under the Bosma–Lenstra addition morphism (`WeierstrassCurve.grpObjProjModel`). It is
therefore an abelian scheme over `Spec R`, `W.toAbelianScheme`, whose zero section is
`[0 : 1 : 0]`.

Extending the coefficients of `W` along a ring homomorphism `f : R →+* R'` corresponds to base
change of this abelian scheme along `Spec f` (`WeierstrassCurve.toAbelianSchemeBaseChangeIso`).

In particular, an elliptic Weierstrass curve over the fraction field `K` of a ring `R` whose
equation has coefficients in `R` and discriminant a unit of `R` extends to an abelian scheme over
`Spec R`; this is the input for good reduction of elliptic curves in the sense of abelian schemes.

## Main definitions

* `WeierstrassCurve.toAbelianScheme W`: the projective model of an elliptic Weierstrass curve `W`
  over `R`, as an abelian scheme over `Spec R`.
* `WeierstrassCurve.toAbelianSchemeBaseChangeIso W f`: the isomorphism of abelian schemes over
  `Spec R'` between `(W.map f).toAbelianScheme` and the base change of `W.toAbelianScheme` along
  `Spec f`.

## Main results

* `WeierstrassCurve.toAbelianScheme_toOver`: the underlying scheme over `Spec R` is the projective
  model of `W`.
* `WeierstrassCurve.toOverHom_toAbelianSchemeBaseChangeIso_hom`: the base change isomorphism of
  abelian schemes is the base change isomorphism `projModelOverBaseChangeIso` of projective models.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.1–2.2.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, II.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- **The abelian scheme of an elliptic Weierstrass curve.** For an elliptic Weierstrass curve `W`
over a commutative ring `R`, the projective model `projModel W ⟶ Spec R`, with the group law
`grpObjProjModel`, is a proper smooth group scheme with geometrically connected fibres over
`Spec R`. -/
-- The body is exposed, as for the adapters `AbelianScheme.ofAbelianVariety` and
-- `AbelianScheme.baseChange`, so that the underlying group scheme is definitionally the projective
-- model with its group law.
@[expose] noncomputable def toAbelianScheme : AbelianScheme (Spec (.of R)) where
  toOver := Over.mk W.projModelOver
  grpObj := W.grpObjProjModel
  isProper := W.isProper_projModelOver
  smooth := W.smooth_projModelOver
  geometricallyConnected := inferInstanceAs (GeometricallyConnected W.projModelOver)

/-- The group scheme underlying the abelian scheme of `W` is the projective model of `W` over
`Spec R`. -/
@[simp]
theorem toAbelianScheme_toOver : W.toAbelianScheme.toOver = Over.mk W.projModelOver :=
  (rfl)

/-- The scheme underlying the abelian scheme of `W` is the projective model of `W`. -/
@[simp]
theorem toAbelianScheme_toScheme : W.toAbelianScheme.toScheme = W.projModel :=
  (rfl)

/-- The group object underlying the abelian scheme of `W` is the projective model with its group
law `grpObjProjModel`. -/
theorem grpMk_toAbelianScheme_toOver :
    Grp.mk W.toAbelianScheme.toOver = Grp.mk (Over.mk W.projModelOver) :=
  (rfl)

/-- The zero section of the abelian scheme of `W` is the point `[0 : 1 : 0]`. -/
@[simp]
theorem zeroSection_toAbelianScheme : W.toAbelianScheme.zeroSection = W.projModelZero :=
  (rfl)

section BaseChange

open scoped CategoryTheory.Obj

variable {R' : Type u} [CommRing R'] (f : R →+* R')

/-- **The abelian scheme of an elliptic curve commutes with base change.** For a ring
homomorphism `f : R →+* R'`, the abelian scheme over `Spec R'` of `W.map f` is isomorphic to the
base change of the abelian scheme of `W` along `Spec f`. Its underlying isomorphism over `Spec R'`
is the base change isomorphism `projModelOverBaseChangeIso` of projective models
(`WeierstrassCurve.toOverHom_toAbelianSchemeBaseChangeIso_hom`). -/
noncomputable def toAbelianSchemeBaseChangeIso :
    (W.map f).toAbelianScheme ≅ W.toAbelianScheme.baseChange (Spec.map (CommRingCat.ofHom f)) where
  hom := AbelianScheme.homMk (W.projModelOverBaseChangeIso f).hom
    (W.isMonHom_projModelOverBaseChangeIso_hom f).one_hom
    (W.isMonHom_projModelOverBaseChangeIso_hom f).mul_hom
  -- The group laws `homMk` expects are those of the abelian schemes, which agree with the ones in
  -- the `IsMonHom` instances only after unfolding, so the instances are passed as terms.
  inv := AbelianScheme.homMk (W.projModelOverBaseChangeIso f).inv
    (inferInstance : IsMonHom (W.projModelOverBaseChangeIso f).inv).one_hom
    (inferInstance : IsMonHom (W.projModelOverBaseChangeIso f).inv).mul_hom
  hom_inv_id := AbelianScheme.toOverHom_injective <| (AbelianScheme.toOverHom_comp _ _).trans <|
    (congrArg₂ (· ≫ ·) (AbelianScheme.toOverHom_homMk _ _ _)
      (AbelianScheme.toOverHom_homMk _ _ _)).trans <|
        (W.projModelOverBaseChangeIso f).hom_inv_id.trans
          (AbelianScheme.toOverHom_id (W.map f).toAbelianScheme).symm
  inv_hom_id := AbelianScheme.toOverHom_injective <| (AbelianScheme.toOverHom_comp _ _).trans <|
    (congrArg₂ (· ≫ ·) (AbelianScheme.toOverHom_homMk _ _ _)
      (AbelianScheme.toOverHom_homMk _ _ _)).trans <|
        (W.projModelOverBaseChangeIso f).inv_hom_id.trans
          (AbelianScheme.toOverHom_id (W.toAbelianScheme.baseChange _)).symm

/-- The isomorphism over `Spec R'` underlying `toAbelianSchemeBaseChangeIso` is the base change
isomorphism `projModelOverBaseChangeIso` of projective models. -/
@[simp]
theorem toOverHom_toAbelianSchemeBaseChangeIso_hom :
    AbelianScheme.toOverHom (W.toAbelianSchemeBaseChangeIso f).hom =
      (W.projModelOverBaseChangeIso f).hom := by
  rw [toAbelianSchemeBaseChangeIso]
  exact AbelianScheme.toOverHom_homMk _ _ _

/-- The inverse of `toAbelianSchemeBaseChangeIso` is, over `Spec R'`, the inverse of the base
change isomorphism `projModelOverBaseChangeIso` of projective models. -/
@[simp]
theorem toOverHom_toAbelianSchemeBaseChangeIso_inv :
    AbelianScheme.toOverHom (W.toAbelianSchemeBaseChangeIso f).inv =
      (W.projModelOverBaseChangeIso f).inv := by
  rw [toAbelianSchemeBaseChangeIso]
  exact AbelianScheme.toOverHom_homMk _ _ _

end BaseChange

end WeierstrassCurve
