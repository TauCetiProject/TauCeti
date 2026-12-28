/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Reflection.Quotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero
import TauCeti.AlgebraicGeometry.Curves.Genus.One.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# The auxiliary elliptic curve of the cubic cover

Let `W` be an elliptic curve over a perfect field `F` in which `2` and `3` are invertible, let `R`
be a rational point and `n` an integer divisible by `3`, and put `S = n • R`, assumed distinct from
`-S`, `R` and `-R`. Let `C₃ : Y ^ 3 = f` be the cubic cyclic cover of `W` defined by the normalized
cover function, with divisor `(S) - (-S) - n(R) + n(-R)`, and let `w(P, Y) = (-P, Y⁻¹)` be its
reflection. The quotient `D = C₃ / ⟨w⟩` is a smooth proper geometrically integral curve of genus one
over `F` (`WeierstrassCurve.Affine.genus_coverReflectionQuotient_eq_one`), and the image of the
point `(O, 1)` of `C₃` is a rational point of `D`
(`WeierstrassCurve.Affine.coverReflectionQuotientOrigin`).

This file defines the *auxiliary elliptic curve* `A` by a Weierstrass equation over `F` of the
pointed curve `D`. The equation is chosen, and `A` is unique up to a change of variables. On
`F`-points, `A` is the group `Pic⁰ D` of classes of line bundles of degree zero. No root of unity is
needed in `F`.

## Main definitions

* `WeierstrassCurve.Affine.auxiliaryEllipticCurve`: the elliptic curve `A`.
* `WeierstrassCurve.Affine.coverReflectionQuotientIso`: the isomorphism of `D` with the projective
  model of `A`, carrying the rational point of `D` to the origin.
* `WeierstrassCurve.Affine.auxiliaryEllipticCurvePointEquivPicZero`: the isomorphism of groups
  `A(F) ≃ Pic⁰ D`.

## Main results

* `WeierstrassCurve.Affine.exists_variableChange_smul_eq_auxiliaryEllipticCurve`: uniqueness of `A`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Proposition 5.2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Propositions III.3.1 and III.3.4.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
open _root_.AlgebraicGeometry
open scoped IntermediateField

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] [PerfectField F] [NeZero (2 : F)] [NeZero ((3 : ℕ) : F)]
  {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type u} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ 3 = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R) (hn : 3 ∣ n)

include hn in
/-- The quotient `C₃ / ⟨w⟩`, with its origin, has an elliptic Weierstrass model. -/
private theorem exists_auxiliaryEllipticCurve :
    ∃ (A : WeierstrassCurve F) (_ : A.IsElliptic)
      (e : (coverReflectionQuotient hgen hy hS hR hnegR).toScheme ≅ A.projModel),
      e.hom ≫ A.projModelOver =
          (coverReflectionQuotient hgen hy hS hR hnegR).toScheme ↘ Spec (.of F) ∧
        coverReflectionQuotientOrigin hgen hy hS hR hnegR ≫ e.hom = A.projModelZero := by
  obtain ⟨A, hA, e, he⟩ := exists_iso_projModel_of_genus_eq_one F _
    (genus_coverReflectionQuotient_eq_one hgen hy hS hR hnegR rfl (NeZero.ne 2) (by simpa))
    _ (coverReflectionQuotientOrigin_over hgen hy hS hR hnegR)
  exact ⟨A, hA, A.exists_pointed_iso_projModel_of_iso _ _
    (coverReflectionQuotientOrigin_over hgen hy hS hR hnegR) e he.comp_over⟩

/-- **The auxiliary elliptic curve `A` of the cubic cover** `C₃ : Y ^ 3 = f`: a Weierstrass equation
for the quotient `C₃ / ⟨w⟩` by the reflection, a curve of genus one, with the image of `(O, 1)` as
origin (`WeierstrassCurve.Affine.coverReflectionQuotientIso`). -/
noncomputable def auxiliaryEllipticCurve : WeierstrassCurve F :=
  (exists_auxiliaryEllipticCurve hgen hy hS hR hnegR hn).choose

/-- The auxiliary elliptic curve is an elliptic curve. -/
instance : (auxiliaryEllipticCurve hgen hy hS hR hnegR hn).IsElliptic :=
  (exists_auxiliaryEllipticCurve hgen hy hS hR hnegR hn).choose_spec.choose

/-- **The quotient `C₃ / ⟨w⟩` is the auxiliary elliptic curve**: the isomorphism of the quotient
with the projective model of `A`. It carries the image of `(O, 1)` to the origin
(`WeierstrassCurve.Affine.coverReflectionQuotientOrigin_coverReflectionQuotientIso_hom`). -/
noncomputable def coverReflectionQuotientIso :
    (coverReflectionQuotient hgen hy hS hR hnegR).toScheme ≅
      (auxiliaryEllipticCurve hgen hy hS hR hnegR hn).projModel :=
  (exists_auxiliaryEllipticCurve hgen hy hS hR hnegR hn).choose_spec.choose_spec.choose

/-- The isomorphism of `C₃ / ⟨w⟩` with the auxiliary elliptic curve is an isomorphism over `F`. -/
@[reassoc (attr := simp)]
theorem coverReflectionQuotientIso_hom_projModelOver :
    (coverReflectionQuotientIso hgen hy hS hR hnegR hn).hom ≫
        (auxiliaryEllipticCurve hgen hy hS hR hnegR hn).projModelOver =
      (coverReflectionQuotient hgen hy hS hR hnegR).toScheme ↘ Spec (.of F) :=
  (exists_auxiliaryEllipticCurve hgen hy hS hR hnegR hn).choose_spec.choose_spec.choose_spec.1

/-- The isomorphism of `C₃ / ⟨w⟩` with the auxiliary elliptic curve carries the image of `(O, 1)` to
the origin. -/
@[reassoc (attr := simp)]
theorem coverReflectionQuotientOrigin_coverReflectionQuotientIso_hom :
    coverReflectionQuotientOrigin hgen hy hS hR hnegR ≫
        (coverReflectionQuotientIso hgen hy hS hR hnegR hn).hom =
      (auxiliaryEllipticCurve hgen hy hS hR hnegR hn).projModelZero :=
  (exists_auxiliaryEllipticCurve hgen hy hS hR hnegR hn).choose_spec.choose_spec.choose_spec.2

/-- **The auxiliary elliptic curve is unique up to a change of variables**: every Weierstrass curve
whose projective model is isomorphic to `C₃ / ⟨w⟩` over `F` is related to `A` by a change of
variables. The isomorphism need not carry the image of `(O, 1)` to the origin. -/
theorem exists_variableChange_smul_eq_auxiliaryEllipticCurve (A' : WeierstrassCurve F)
    (e : (coverReflectionQuotient hgen hy hS hR hnegR).toScheme ≅ A'.projModel)
    (he : e.hom ≫ A'.projModelOver =
      (coverReflectionQuotient hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) :
    ∃ C : VariableChange F, C • A' = auxiliaryEllipticCurve hgen hy hS hR hnegR hn := by
  -- Translate `A` so that the rational point of the quotient below the origin of `A'` becomes the
  -- origin of `A`.
  obtain ⟨e', he', h0⟩ :=
    (auxiliaryEllipticCurve hgen hy hS hR hnegR hn).exists_pointed_iso_projModel_of_iso _
      (A'.projModelZero ≫ e.inv) (by simp [← he])
      (coverReflectionQuotientIso hgen hy hS hR hnegR hn)
      (coverReflectionQuotientIso_hom_projModelOver hgen hy hS hR hnegR hn)
  obtain ⟨C, ⟨hC, -⟩, -⟩ := existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom
    (e'.symm ≪≫ e) (by simp [he, Iso.inv_comp_eq, he']) (by simp [← h0])
  exact ⟨C, hC⟩

/-- The isomorphism of `C₃ / ⟨w⟩` with the auxiliary elliptic curve is a morphism over `F`. -/
instance : (coverReflectionQuotientIso hgen hy hS hR hnegR hn).hom.IsOver (Spec (.of F)) :=
  ⟨coverReflectionQuotientIso_hom_projModelOver hgen hy hS hR hnegR hn⟩

/-- **The points of the auxiliary elliptic curve are `Pic⁰` of the quotient `C₃ / ⟨w⟩`**: the
composite of the identification of `A(F)` with `Pic⁰` of the projective model of `A` and pullback of
line bundles along the isomorphism `C₃ / ⟨w⟩ ≅ A`. -/
noncomputable def auxiliaryEllipticCurvePointEquivPicZero :
    (auxiliaryEllipticCurve hgen hy hS hR hnegR hn).toAffine.Point ≃+
      LineBundleClass.picZero F (coverReflectionQuotient hgen hy hS hR hnegR).toScheme :=
  (pointAddEquivPicZero (auxiliaryEllipticCurve hgen hy hS hR hnegR hn)).trans
    (LineBundleClass.picZeroPullbackEquiv (coverReflectionQuotientIso hgen hy hS hR hnegR hn))

/-- The class on `C₃ / ⟨w⟩` attached to a point `P` of the auxiliary elliptic curve is the pullback
of the class attached to `P` on the projective model. -/
@[simp]
theorem coe_auxiliaryEllipticCurvePointEquivPicZero_apply
    (P : (auxiliaryEllipticCurve hgen hy hS hR hnegR hn).toAffine.Point) :
    (auxiliaryEllipticCurvePointEquivPicZero hgen hy hS hR hnegR hn P :
        Additive (LineBundleClass (coverReflectionQuotient hgen hy hS hR hnegR).toScheme)) =
      Additive.ofMul (LineBundleClass.pullback
        (coverReflectionQuotientIso hgen hy hS hR hnegR hn).hom
        (pointAddEquivPicZero (auxiliaryEllipticCurve hgen hy hS hR hnegR hn) P :
          Additive (LineBundleClass _)).toMul) := by
  rw [auxiliaryEllipticCurvePointEquivPicZero, AddEquiv.trans_apply,
    LineBundleClass.coe_picZeroPullbackEquiv_apply]

end WeierstrassCurve.Affine
