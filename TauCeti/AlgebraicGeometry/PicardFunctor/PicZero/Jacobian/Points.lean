/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.RationalPoint
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.AlgebraicGeometry.Curves.Picard.AbelJacobiBaseChange
import TauCeti.CategoryTheory.Monoidal.Cartesian.Hom

/-!
# The group of rational points of the Jacobian of a pointed curve

Let `X` be a smooth proper geometrically connected curve over a field `k` with a rational point
`x₀`. The equivalence `picardComponentIdEquivOfSection` identifies the `k`-points of the degree-zero
Picard component with the degree-zero line-bundle classes on `X` itself, compatibly with the group
laws; `picardComponentZeroIdAddEquiv` packages this as an isomorphism onto `Pic⁰ X`. This identifies
the group of `k`-points of the Jacobian of `X` with `Pic⁰ X`; a `k`-point is read as a section over
`𝟙_ (Over (Spec k))` through `specSectionsMulEquiv` and transported along `jacobian_toOver` by
`Hom.mulEquivCongrRight`.

## Main declarations

* `TauCeti.AlgebraicGeometry.jacobianPointsAddEquivPicZero`: the group of `k`-points of the
  Jacobian is `Pic⁰ X`.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

-- Both are needed to state `LineBundleClass.picZero k X`; no instance can derive them, since
-- `k` is not determined by `X`.
variable [IsIntegral X] [Fact (∀ y : X, Order.coheight y ≤ 1)]

-- The monoidal unit `𝟙_ (Over (Spec k))` is `Over.mk (𝟙 (Spec k))` by definition. This composite
-- relies on that identification: the middle equivalence lands in morphisms out of
-- `𝟙_ (Over (Spec k))`, while `picardComponentZeroIdAddEquiv` takes morphisms out of
-- `Over.mk (𝟙 (Spec k))`. The two theorems below use the same identification.
/-- **The rational points of the Jacobian of a pointed curve are its group `Pic⁰`.** Let `X` be a
smooth proper geometrically connected curve over `k` with a rational point `x₀`. This sends a
`k`-point of the Jacobian to the corresponding degree-zero line-bundle class on `X`; addition of
points becomes tensor product of line bundles. -/
def jacobianPointsAddEquivPicZero :
    (jacobian (X ↘ Spec (.of k))).Points k ≃+ LineBundleClass.picZero k X :=
  (specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm.toAdditive.trans <|
    (Hom.mulEquivCongrRight (eqToIso (jacobian_toOver (X ↘ Spec (.of k))))
      (𝟙_ (Over (Spec (.of k))))).toAdditive.trans
        (picardComponentZeroIdAddEquiv hx₀)

/-- The class assigned to a `k`-point of the Jacobian is the line-bundle class on `X` of the
corresponding point of the degree-zero Picard component. -/
@[simp]
theorem coe_jacobianPointsAddEquivPicZero
    (P : (jacobian (X ↘ Spec (.of k))).Points k) :
    (jacobianPointsAddEquivPicZero hx₀ P : Additive (LineBundleClass X)).toMul =
      (picardComponentIdEquivOfSection hx₀ 0
        ((specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm P.toMul ≫
          eqToHom (jacobian_toOver (X ↘ Spec (.of k))))).val := by
  -- Uses the identification of `𝟙_ (Over (Spec k))` with `Over.mk (𝟙 (Spec k))`
  -- noted at `jacobianPointsAddEquivPicZero`.
  unfold jacobianPointsAddEquivPicZero
  erw [AddEquiv.trans_apply, AddEquiv.trans_apply, coe_picardComponentZeroIdAddEquiv,
    MulEquiv.toAdditive_apply_apply, MulEquiv.toAdditive_apply_apply]
  erw [Hom.mulEquivCongrRight_eq_comp, eqToIso.hom, MulEquiv.toAdditive_apply_apply, toMul_ofMul]

/-- The section of the relative Picard sheaf attached to the class on `X` of a rational point `P` of
the Jacobian is, after identifying degree-zero sections with sections of the relative Picard sheaf,
the section that `P` gives under `jacobianRepresentableBy`. -/
theorem relativePicardDegreeZeroFppfSheafIso_inv_ofLineBundleClass_jacobianPointsAddEquivPicZero
    (P : (jacobian (X ↘ Spec (.of k))).Points k) :
    (relativePicardDegreeZeroFppfSheafIso (X ↘ Spec (.of k))).inv.app
        (op (Over.mk (𝟙 (Spec (.of k)))))
        ⟨picardSheafPoints.ofLineBundleClass (X ↘ Spec (.of k))
            (.ofMul (jacobianPointsAddEquivPicZero hx₀ P : Additive (LineBundleClass X)).toMul),
          by
          rw [coe_jacobianPointsAddEquivPicZero, ofLineBundleClass_picardComponentIdEquivOfSection]
          -- Uses the identification of `𝟙_ (Over (Spec k))` with `Over.mk (𝟙 (Spec k))`
          -- noted at `jacobianPointsAddEquivPicZero`.
          exact ((picardComponentRepresentableBy (X ↘ Spec (.of k)) 0).homEquiv _).prop⟩ =
      (jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv
        ((specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm P.toMul) := by
  -- Uses the identification of `𝟙_ (Over (Spec k))` with `Over.mk (𝟙 (Spec k))`
  -- noted at `jacobianPointsAddEquivPicZero`.
  rw [jacobianRepresentableBy_homEquiv, picardComponentZeroRepresentableBy_homEquiv]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [coe_jacobianPointsAddEquivPicZero, ofLineBundleClass_picardComponentIdEquivOfSection]

/-- The Abel–Jacobi image of the base point is the zero point of the Jacobian, so its class in
`Pic⁰ X` is zero. -/
theorem jacobianPointsAddEquivPicZero_basePoint_comp_abelJacobi_eq_zero :
    jacobianPointsAddEquivPicZero hx₀
      (Additive.ofMul (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) ≫
        basePoint hx₀ (𝟙_ (Over (Spec (.of k)))) ≫
          abelJacobi (X ↘ Spec (.of k)) hx₀ (jacobianRepresentableBy (X ↘ Spec (.of k))))) =
      0 := by
  rw [← map_zero (jacobianPointsAddEquivPicZero hx₀)]
  congr 1
  apply Additive.toMul.injective
  rw [toMul_ofMul, toMul_zero]
  have h : basePoint hx₀ (𝟙_ (Over (Spec (.of k)))) ≫
      abelJacobi (X ↘ Spec (.of k)) hx₀ (jacobianRepresentableBy (X ↘ Spec (.of k))) = 1 :=
    (isAlbanese_abelJacobi_jacobian (f := X ↘ Spec (.of k)) (hx₀ := hx₀)).comp_eq_one
  rw [h]
  simp

end

end TauCeti.AlgebraicGeometry
