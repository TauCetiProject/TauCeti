/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Scheme-valued points of a closed subgroup scheme of `GLₙ` over `ℤ`

Let `I` be a Hopf ideal of the coordinate ring of `GLₙ` over `ℤ`, and `G` the group scheme it
defines: the spectrum of the quotient, or a group scheme `G` equal to it by `hG`. Let `P` present
the group of matrices over a commutative ring `A` cut out by `I`. This file identifies the group of
morphisms `Spec A ⟶ G` over `ℤ` with that group of matrices, and the sections `Spec ℤ ⟶ G` with
the integral matrices. Under these identifications the left translation of the scheme `G` by the
section attached to an integral matrix `m` multiplies points by `m`.

## Main definitions

* `GeneralLinear.IntegralPointsPresentation.schemePointsMulEquiv`: morphisms from `Spec A` to the
  group scheme, as matrices.
* `GeneralLinear.IntegralPointsPresentation.integralSection`: integral matrices as sections over
  `ℤ` of the group scheme.

## Main results

* `GeneralLinear.IntegralPointsPresentation.schemePointsMulEquiv_comp_quotientSpecι`: composing with
  the closed immersion into `GLₙ` is the inclusion of the matrix points into `GLₙ(A)`.
* `GeneralLinear.IntegralPointsPresentation.schemePointsMulEquiv_mapValue`: the identification of
  scheme-valued points with matrices commutes with change of the value ring.
* `GeneralLinear.IntegralPointsPresentation.schemePointsMulEquiv_comp_leftTranslation`: translation
  by an integral point is multiplication on points.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.GeneralLinear.IntegralPointsPresentation

noncomputable section

variable {n : ℕ} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)}
variable {A B : Type} [CommRing A] [CommRing B]
variable {G : Grp (Over (Spec (CommRingCat.of ℤ)))}
variable (hG : G = (hopfSpec (CommRingCat.of ℤ)).obj
  (Opposite.op (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I)))

/-- **Scheme-valued points are matrix points**: the group of morphisms from `Spec A` to the closed
subgroup scheme of `GLₙ` over `ℤ` defined by `I` is the group of matrices over `A` cut out by
`I`. -/
def schemePointsMulEquiv (P : IntegralPointsPresentation n I A) :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ G.X) ≃* P.val :=
  (CommHopfAlgCat.mapMulEquivOfPresentation _ A hG).symm.trans
    (P.mulEquiv (A := CommAlgCat.of ℤ A))

/-- The matrix of the morphism attached to a homomorphism out of the coordinate algebra is the
matrix of the homomorphism. -/
@[simp]
theorem schemePointsMulEquiv_mapMulEquivOfPresentation (P : IntegralPointsPresentation n I A)
    (q : WithConv (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I →ₐ[ℤ] A)) :
    P.schemePointsMulEquiv hG (CommHopfAlgCat.mapMulEquivOfPresentation _ A hG q) =
      P.mulEquiv (A := CommAlgCat.of ℤ A) q := by
  rw [schemePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- The morphism of schemes underlying a matrix point is the spectrum of evaluation at the
point. -/
theorem schemePointsMulEquiv_symm_apply_left (P : IntegralPointsPresentation n I A)
    (hX : G.X.left =
      Spec (CommRingCat.of (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))) (g : P.val) :
    ((P.schemePointsMulEquiv hG).symm g).left =
      Spec.map (CommRingCat.ofHom
        ((P.mulEquiv (A := CommAlgCat.of ℤ A)).symm g).ofConv.toRingHom) ≫ eqToHom hX.symm := by
  rw [schemePointsMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]
  exact CommHopfAlgCat.mapMulEquivOfPresentation_apply_left _ A hG hX _

/-- **The matrix of a scheme-valued point is the matrix of its inclusion into `GLₙ`**: composing
with the closed immersion `i` of the subgroup scheme into `GLₙ` is the inclusion of the matrices cut
out by `I` into `GLₙ(A)`. -/
theorem schemePointsMulEquiv_comp_quotientSpecι (P : IntegralPointsPresentation n I A)
    {i : G ⟶ groupScheme ℤ n}
    (hi : i = eqToHom hG ≫ CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra ℤ n) I ≫
      eqToHom (groupScheme_def ℤ n).symm)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ G.X) :
    GeneralLinear.schemePointsMulEquiv n A (p ≫ i.hom.hom) =
      (P.schemePointsMulEquiv hG p : Matrix.GeneralLinearGroup (Fin n) A) := by
  obtain ⟨q, rfl⟩ := (CommHopfAlgCat.mapMulEquivOfPresentation _ A hG).surjective p
  have h := CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain (R := ℤ) A
    (GeneralLinear.groupScheme_def ℤ n) hG (GeneralLinear.groupSchemePointMulEquiv n A)
    (CommHopfAlgCat.mapMulEquivOfPresentation _ A hG)
    (GeneralLinear.groupSchemePointMulEquiv_apply_left n A)
    (CommHopfAlgCat.mapMulEquivOfPresentation_apply_left _ A hG
      (congrArg (fun K : Grp (Over (Spec (CommRingCat.of ℤ))) => K.X.left) hG))
    (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra ℤ n) I) q
  rw [hi, CommHopfAlgCat.quotientSpecι_def, h, schemePointsMulEquiv_mapMulEquivOfPresentation,
    coe_mulEquiv_apply]
  -- The quotient point carries the coercion of a `GrpCat` element, which `rw` will not identify
  -- with the plain convolution point the general-linear comparison is stated for.
  exact GeneralLinear.schemePointsMulEquiv_groupSchemePointMulEquiv (R := ℤ) n A _

/-- The identification of scheme-valued points with matrices commutes with change of the value
ring. -/
theorem schemePointsMulEquiv_mapValue (P : IntegralPointsPresentation n I A)
    (Q : IntegralPointsPresentation n I B) (f : A →ₐ[ℤ] B)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ G.X) :
    Q.schemePointsMulEquiv hG
        ((Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) ≫ p) =
      P.map Q f.toRingHom (P.schemePointsMulEquiv hG p) := by
  rw [schemePointsMulEquiv, schemePointsMulEquiv]
  refine CommHopfAlgCat.mapMulEquivOfPresentation_symm_trans_mapValue _ f _ _ _ _ (fun q => ?_) p
  have h := P.mulEquiv_mapPoints Q (CommAlgCat.ofHom f) q
  rwa [HopfAlgebra.mapPoints_apply, CommAlgCat.hom_ofHom, ← AlgHom.mapValue_apply,
    ← AlgHom.toRingHom_eq_coe] at h

/-- The integral matrices cut out by `I` are the sections `Spec ℤ ⟶ G` of the group scheme, as
groups: the section given by an integral matrix corresponds to the `ℤ`-valued point of the scheme
`G`. -/
def integralSection (P : IntegralPointsPresentation n I ℤ) :
    P.val ≃* (𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ G.X) :=
  (P.schemePointsMulEquiv hG).symm.trans (specSectionsMulEquiv ℤ G.X).symm

/-- The integral matrix of a section is the matrix of its restriction to `Spec ℤ`. -/
theorem integralSection_symm_apply (P : IntegralPointsPresentation n I ℤ)
    (x : 𝟙_ (Over (Spec (CommRingCat.of ℤ))) ⟶ G.X) :
    (P.integralSection hG).symm x = P.schemePointsMulEquiv hG (toUnit _ ≫ x) := by
  rw [integralSection, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.symm_symm,
    specSectionsMulEquiv_apply]

/-- The section given by an integral matrix `m`, restricted to `Spec A`, is the image of `m` in the
`A`-valued points. -/
theorem toUnit_comp_integralSection (P : IntegralPointsPresentation n I ℤ)
    (Q : IntegralPointsPresentation n I A) (m : P.val) :
    toUnit ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ))) ≫ P.integralSection hG m =
      (Q.schemePointsMulEquiv hG).symm (P.map Q (Int.castRingHom A) m) := by
  rw [MulEquiv.eq_symm_apply, integralSection, MulEquiv.trans_apply, ← comp_toUnit_assoc
      ((Spec.map (CommRingCat.ofHom (Algebra.ofId ℤ A).toRingHom)).asOver (Spec (.of ℤ))),
    toUnit_comp_specSectionsMulEquiv_symm, P.schemePointsMulEquiv_mapValue hG Q,
    MulEquiv.apply_symm_apply, RingHom.ext_int (Int.castRingHom A) (Algebra.ofId ℤ A).toRingHom]

/-- The underlying morphism of the section given by an integral matrix is the spectrum of evaluation
at the matrix. -/
theorem integralSection_left (P : IntegralPointsPresentation n I ℤ)
    (hX : G.X.left =
      Spec (CommRingCat.of (CommHopfAlgCat.quotient (coordinateHopfAlgebra ℤ n) I))) (m : P.val) :
    (P.integralSection hG m).left =
      Spec.map (CommRingCat.ofHom
        ((P.mulEquiv (A := CommAlgCat.of ℤ ℤ)).symm m).ofConv.toRingHom) ≫ eqToHom hX.symm := by
  rw [← P.schemePointsMulEquiv_symm_apply_left hG hX, ← toUnit_comp_specSectionsMulEquiv_symm ℤ _
    ((P.schemePointsMulEquiv hG).symm m), ← MulEquiv.trans_apply, ← integralSection,
    Over.comp_left, Over.toUnit_left, specZIsTerminal.hom_ext (Over.hom _) (𝟙 _)]
  -- `rw` cannot cancel the identity: the underlying scheme of the monoidal unit over `Spec ℤ` is
  -- `Spec ℤ` only after unfolding.
  exact (Category.id_comp _).symm

/-- **Left translation of the group scheme by an integral matrix `m` is multiplication by `m` on
points** with values in every commutative ring. -/
theorem schemePointsMulEquiv_comp_leftTranslation (P : IntegralPointsPresentation n I ℤ)
    (Q : IntegralPointsPresentation n I A) (m : P.val)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶ G.X) :
    Q.schemePointsMulEquiv hG (p ≫ (leftTranslation (P.integralSection hG m)).hom) =
      P.map Q (Int.castRingHom A) m * Q.schemePointsMulEquiv hG p := by
  rw [comp_leftTranslation_hom, map_mul, P.toUnit_comp_integralSection hG Q,
    MulEquiv.apply_symm_apply]

end

end TauCeti.GeneralLinear.IntegralPointsPresentation
