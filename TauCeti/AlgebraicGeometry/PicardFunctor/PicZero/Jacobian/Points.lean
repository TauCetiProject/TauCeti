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

/-!
# The group of rational points of the Jacobian of a pointed curve

Let `X` be a smooth proper geometrically connected curve over a field `k` with a rational point
`x₀`. The equivalence `picardComponentIdEquivOfSection` identifies the `k`-points of the
degree-zero Picard component with the degree-zero line-bundle classes on `X` itself, compatibly
with the group laws. This identifies the group of `k`-points of the Jacobian of `X` with
`Pic⁰ X`; a `k`-point is read as a section over `𝟙_ (Over (Spec k))`
through `specSectionsMulEquiv` and transported along `jacobian_toOver` by `Hom.mulEquivCongrRight`.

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

/-- The rational points of the degree-zero Picard component form the additive group `Pic⁰ X`,
through `picardComponentIdEquivOfSection`. -/
private def picardComponentZeroIdAddEquiv :
    Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0) ≃+
      LineBundleClass.picZero k X where
  toFun φ := ⟨Additive.ofMul (picardComponentIdEquivOfSection hx₀ 0 φ.toMul).val,
    (LineBundleClass.mem_picZero_iff k).2 (picardComponentIdEquivOfSection hx₀ 0 φ.toMul).property⟩
  invFun a := Additive.ofMul ((picardComponentIdEquivOfSection hx₀ 0).symm
    ⟨a.val.toMul, (LineBundleClass.mem_picZero_iff k).1 a.property⟩)
  left_inv φ := by simp
  right_inv a := by
    apply Subtype.ext
    simp
  map_add' φ ψ := by
    apply Subtype.ext
    let : (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))).Over (Spec (.of k)) :=
      ⟨pullback.fst _ _⟩
    -- Addition in `Additive` is the product of the underlying monoids, and the value of the
    -- equivalence is the class given by `picardComponentIdEquivOfSection`.
    change Additive.ofMul (picardComponentIdEquivOfSection hx₀ 0 (φ.toMul * ψ.toMul)).val =
      Additive.ofMul ((picardComponentIdEquivOfSection hx₀ 0 φ.toMul).val *
        (picardComponentIdEquivOfSection hx₀ 0 ψ.toMul).val)
    simp only [coe_picardComponentIdEquivOfSection,
      ← picardComponentZeroToLineBundleClassOfSection_apply, map_mul, LineBundleClass.pullback_mul]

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
  let s : 𝟙_ (Over (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver :=
    (specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm P.toMul
  let e := eqToIso (jacobian_toOver (X ↘ Spec (.of k)))
  have htransport :
      Hom.mulEquivCongrRight e (𝟙_ (Over (Spec (.of k)))) s =
        s ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k))) :=
    (Hom.mulEquivCongrRight_apply e _ s).trans <|
      (DFunLike.congr_fun (MonCat.hom_ofHom _) s).trans <|
        (IsMonHom.monoidHom_apply e.hom _ s).trans <|
          congrArg (fun f ↦ s ≫ f) (eqToIso.hom _)
  let t := (Hom.mulEquivCongrRight e (𝟙_ (Over (Spec (.of k))))).toAdditive
    ((specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm.toAdditive P)
  have hcomp : jacobianPointsAddEquivPicZero hx₀ P = picardComponentZeroIdAddEquiv hx₀ t :=
    (AddEquiv.trans_apply _ _ P).trans (AddEquiv.trans_apply _ _ _)
  have ht : t.toMul = Hom.mulEquivCongrRight e (𝟙_ (Over (Spec (.of k)))) s := by
    dsimp only [t, s]
    exact congrArg Additive.toMul <|
      (MulEquiv.toAdditive_apply_apply _ _).trans <|
        congrArg Additive.ofMul <| congrArg _ <| congrArg Additive.toMul <|
          MulEquiv.toAdditive_apply_apply _ _
  -- By definition, `picardComponentZeroIdAddEquiv` sends a point to its value under
  -- `picardComponentIdEquivOfSection`.
  have hzero :
      ((picardComponentZeroIdAddEquiv hx₀ t : LineBundleClass.picZero k X) :
        Additive (LineBundleClass X)).toMul =
      (picardComponentIdEquivOfSection hx₀ 0 t.toMul).val := rfl
  exact (congrArg (fun a : LineBundleClass.picZero k X ↦
        (a : Additive (LineBundleClass X)).toMul) hcomp).trans <|
    hzero.trans <| congrArg (fun q ↦ (picardComponentIdEquivOfSection hx₀ 0 q).val)
      (ht.trans htransport)

/-- The class on `X` assigned to a rational point `P` of the Jacobian represents, on the fibre
over the identity, the same section of the relative Picard sheaf as `P` does under
`jacobianRepresentableBy`, up to the identification of degree-zero sections with sections of the
relative Picard sheaf. -/
theorem relativePicardToFppfSheaf_app_mk_jacobianPointsAddEquivPicZero
    (P : (jacobian (X ↘ Spec (.of k))).Points k) :
    (relativePicardDegreeZeroFppfSheafIso (X ↘ Spec (.of k))).inv.app
        (op (Over.mk (𝟙 (Spec (.of k)))))
        ⟨(relativePicardToFppfSheaf (X ↘ Spec (.of k))).app
            (op (Over.mk (𝟙 (Spec (.of k)))))
            (relativePicardAddPresheafMk (X ↘ Spec (.of k)) _
              (LineBundleClass.pullback
                (pullback.snd (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)))
                (jacobianPointsAddEquivPicZero hx₀ P : Additive (LineBundleClass X)).toMul)),
          by
            rw [coe_jacobianPointsAddEquivPicZero, pullback_picardComponentIdEquivOfSection,
              relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection]
            exact ((picardComponentRepresentableBy (X ↘ Spec (.of k)) 0).homEquiv _).prop⟩ =
      (jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv
        ((specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm P.toMul) := by
  rw [jacobianRepresentableBy_homEquiv, picardComponentZeroRepresentableBy_homEquiv]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [coe_jacobianPointsAddEquivPicZero, pullback_picardComponentIdEquivOfSection,
    relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection]

/-- The Abel–Jacobi image of the base point is the zero point of the Jacobian, so its class in
`Pic⁰ X` is zero. -/
theorem jacobianPointsAddEquivPicZero_basePoint_comp_abelJacobi :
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
