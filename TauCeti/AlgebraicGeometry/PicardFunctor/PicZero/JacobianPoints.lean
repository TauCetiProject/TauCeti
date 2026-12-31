/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.RationalPoint
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian

/-!
# Rational points of the Picard components and the Jacobian of a pointed curve

Let `X` be an integral scheme over a field `k` with a rational point `x₀`. The fibre of `X` over the
identity `Spec k ⟶ Spec k` is isomorphic to `X`, so the `k`-points of `Picᵈ_{X/k}` are the
degree-`d` line-bundle classes on `X` itself. For a smooth proper geometrically connected curve,
this identifies the group of `k`-points of its Jacobian with `Pic⁰ X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.picardComponentIdEquivOfSection`: the `k`-points of `Picᵈ_{X/k}`
  are the degree-`d` classes on `X`;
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

/-! ### The fibre over the identity -/

private local instance : (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))).Over (Spec (.of k)) :=
  ⟨pullback.fst _ _⟩

local instance [IsIntegral X] :
    IsIntegral (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))) :=
  isIntegral_of_isOpenImmersion (pullback.snd (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)))

private def identityFiberPoint :
    Spec (.of k) ⟶ pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) :=
  pullback.lift (𝟙 _) x₀ (by rw [Category.id_comp, hx₀])

private theorem identityFiberPoint_fst :
    identityFiberPoint hx₀ ≫ pullback.fst (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) = 𝟙 _ :=
  pullback.lift_fst _ _ _

private def identityFiberIso : pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) ≅ X :=
  asIso (pullback.snd (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)))

private theorem identityFiberIso_hom_comp :
    (identityFiberIso (k := k) (X := X)).hom ≫ (X ↘ Spec (.of k)) =
      pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) ↘ Spec (.of k) :=
  (pullback.condition (f := 𝟙 _) (g := X ↘ Spec (.of k))).symm.trans (Category.comp_id _)

private theorem identityFiberIso_inv_comp :
    (identityFiberIso (k := k) (X := X)).inv ≫
        (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) ↘ Spec (.of k)) =
      X ↘ Spec (.of k) :=
  (Iso.inv_comp_eq _).2 identityFiberIso_hom_comp.symm

/-! ### The points of `Picᵈ` -/

section Degree

variable [UniversallyClosed (X ↘ Spec (.of k))] [QuasiSeparated (X ↘ Spec (.of k))]
  [IsIntegral X] (d : ℤ) [HasPicardComponent (X ↘ Spec (.of k)) d]

/-- **The rational points of `Picᵈ` of a pointed integral scheme over `k`.** If `X` is an integral
scheme over `k` with a rational point `x₀`, the `k`-points of its degree-`d` Picard component are
the line-bundle classes of degree `d` on `X` itself. -/
def picardComponentIdEquivOfSection :
    (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d) ≃
      {a : LineBundleClass X // a.eulerDegree k = d} :=
  (picardComponentEquivOfSection (X ↘ Spec (.of k)) (𝟙 _) (identityFiberPoint hx₀)
      (identityFiberPoint_fst hx₀) d).trans
    ((LineBundleClass.pullbackEquiv (identityFiberIso (k := k) (X := X)).symm).toEquiv.subtypeEquiv
      fun a ↦ by
        rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, LineBundleClass.pullbackEquiv_apply,
          Iso.symm_hom,
          LineBundleClass.eulerDegree_pullback_of_isIso _ identityFiberIso_inv_comp])

/-- Pulling the class `picardComponentIdEquivOfSection` back to the fibre over the identity gives
the class on that fibre read by `picardComponentEquivOfSection`. -/
theorem pullback_picardComponentIdEquivOfSection
    (φ : Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) d) :
    LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)))
        (picardComponentIdEquivOfSection hx₀ d φ).val =
      (picardComponentEquivOfSection (X ↘ Spec (.of k)) (𝟙 _)
        (pullback.lift (𝟙 _) x₀ (by rw [Category.id_comp, hx₀]))
        (pullback.lift_fst _ _ _) d φ).val := by
  simp only [picardComponentIdEquivOfSection, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, LineBundleClass.pullbackEquiv_apply, Iso.symm_hom]
  rw [show pullback.snd (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) =
      (identityFiberIso (k := k) (X := X)).hom from rfl,
    LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id]
  rfl

end Degree

/-! ### The group of `k`-points of the Jacobian -/

section Group

variable [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

private theorem jacobianToPicardComponent_mul
    (φ ψ : Over.mk (𝟙 (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver) :
    (φ * ψ) ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k))) =
      (φ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k)))) *
        (ψ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k)))) := by
  apply (picardComponentZeroRepresentableBy (X ↘ Spec (.of k))).homEquiv.injective
  rw [← jacobianRepresentableBy_homEquiv, jacobianRepresentableBy_homEquiv_mul,
    jacobianRepresentableBy_homEquiv, jacobianRepresentableBy_homEquiv,
    picardComponentZeroRepresentableBy_homEquiv_mul]

/-- Transport of morphisms into the Jacobian to morphisms into the degree-zero Picard component,
as a group isomorphism. -/
private def jacobianToPicardComponentMulEquiv :
    (Over.mk (𝟙 (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver) ≃*
      (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0) where
  toFun φ := φ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k)))
  invFun φ := φ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k))).symm
  left_inv φ := by simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  right_inv φ := by simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  map_mul' := jacobianToPicardComponent_mul

variable [IsIntegral X] [Fact (∀ y : X, Order.coheight y ≤ 1)]

private local instance :
    IsProper (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) ↘ Spec (.of k)) :=
  inferInstanceAs (IsProper (pullback.fst (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))))

private local instance :
    Fact (∀ y : ↥(pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))), Order.coheight y ≤ 1) :=
  ⟨fun y ↦ by
    rw [← coheight_eq_of_isOpenImmersion
      (pullback.snd (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)))]
    exact (Fact.out : ∀ y : X, Order.coheight y ≤ 1) _⟩

private local instance : (identityFiberIso (k := k) (X := X)).hom.IsOver (Spec (.of k)) :=
  ⟨identityFiberIso_hom_comp⟩

private def identityFiberZeroHom :=
  picardComponentZeroToLineBundleClassOfSection (X ↘ Spec (.of k)) (𝟙 _)
    (identityFiberPoint hx₀) (identityFiberPoint_fst hx₀)

private def fiberRangeAddEquiv :
    Additive (identityFiberZeroHom hx₀).range ≃+
      LineBundleClass.picZero k (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))) where
  toFun a := ⟨Additive.ofMul (a.toMul : LineBundleClass _), by
    rw [LineBundleClass.mem_picZero_iff, toMul_ofMul]
    exact (mem_range_picardComponentZeroToLineBundleClassOfSection_iff _ _ _ _ _).1
      a.toMul.property⟩
  invFun a := Additive.ofMul ⟨a.val.toMul,
    (mem_range_picardComponentZeroToLineBundleClassOfSection_iff _ _ _ _ _).2 (by
      have h := a.property
      rw [LineBundleClass.mem_picZero_iff] at h
      exact h)⟩
  left_inv a := by
    apply Additive.toMul.injective
    exact Subtype.ext (toMul_ofMul _)
  right_inv a := Subtype.ext (ofMul_toMul _)
  map_add' a b := Subtype.ext (ofMul_mul _ _)

private def picardComponentZeroIdAddEquiv :
    Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0) ≃+
      LineBundleClass.picZero k X :=
  ((MulEquiv.toAdditive (MonoidHom.ofInjective
      (picardComponentZeroToLineBundleClassOfSection_injective (X ↘ Spec (.of k)) (𝟙 _)
        (identityFiberPoint hx₀) (identityFiberPoint_fst hx₀)))).trans
    (fiberRangeAddEquiv hx₀)).trans
      (LineBundleClass.picZeroPullbackAddEquiv (k := k)
        (identityFiberIso (k := k) (X := X))).symm

private theorem coe_picardComponentZeroIdAddEquiv
    (φ : Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0)) :
    (picardComponentZeroIdAddEquiv hx₀ φ : Additive (LineBundleClass X)) =
      Additive.ofMul (LineBundleClass.pullback (identityFiberIso (k := k) (X := X)).inv
        (identityFiberZeroHom hx₀ φ.toMul)) := by
  change (((LineBundleClass.picZeroPullbackAddEquiv (k := k)
      (identityFiberIso (k := k) (X := X))).symm _) : Additive (LineBundleClass X)) = _
  rw [LineBundleClass.coe_picZeroPullbackAddEquiv_symm_apply]
  rfl

/-- **The rational points of the Jacobian of a pointed curve are its group `Pic⁰`.** Let `X` be an
integral smooth proper geometrically connected curve over `k` with a rational point `x₀`. This
sends a `k`-point of the Jacobian to the corresponding degree-zero line-bundle class on `X`;
addition of points becomes tensor product of line bundles. -/
def jacobianPointsAddEquivPicZero :
    (jacobian (X ↘ Spec (.of k))).Points k ≃+ LineBundleClass.picZero k X :=
  (AbelianVariety.Points.overMkIdAddEquiv (jacobian (X ↘ Spec (.of k)))).trans <|
    (MulEquiv.toAdditive (jacobianToPicardComponentMulEquiv (k := k) (X := X))).trans
      (picardComponentZeroIdAddEquiv hx₀)

/-- The class assigned to a `k`-point of the Jacobian is the line-bundle class on `X` of the
corresponding point of the degree-zero Picard component. -/
@[simp]
theorem coe_jacobianPointsAddEquivPicZero
    (P : (jacobian (X ↘ Spec (.of k))).Points k) :
    (jacobianPointsAddEquivPicZero hx₀ P : Additive (LineBundleClass X)).toMul =
      (picardComponentIdEquivOfSection hx₀ 0
        ((AbelianVariety.Points.overMkIdAddEquiv _ P).toMul ≫
          eqToHom (jacobian_toOver (X ↘ Spec (.of k))))).val := by
  rw [jacobianPointsAddEquivPicZero]
  change (picardComponentZeroIdAddEquiv hx₀
    (Additive.ofMul ((AbelianVariety.Points.overMkIdAddEquiv _ P).toMul ≫
      eqToHom (jacobian_toOver (X ↘ Spec (.of k))))) : Additive (LineBundleClass X)).toMul = _
  rw [coe_picardComponentZeroIdAddEquiv, toMul_ofMul, toMul_ofMul]
  simp only [picardComponentIdEquivOfSection, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, LineBundleClass.pullbackEquiv_apply, Iso.symm_hom,
    identityFiberZeroHom, picardComponentZeroToLineBundleClassOfSection_apply]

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
        ((AbelianVariety.Points.overMkIdAddEquiv _ P).toMul) := by
  rw [jacobianRepresentableBy_homEquiv, picardComponentZeroRepresentableBy_homEquiv]
  congr 1
  apply Subtype.ext
  change (relativePicardToFppfSheaf (X ↘ Spec (.of k))).app _ _ = _
  rw [coe_jacobianPointsAddEquivPicZero, pullback_picardComponentIdEquivOfSection,
    relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection]

/-- The Abel–Jacobi image of the base point is the zero point of the Jacobian, so its class in
`Pic⁰ X` is zero. -/
@[simp]
theorem jacobianPointsAddEquivPicZero_basePoint_comp_abelJacobi :
    jacobianPointsAddEquivPicZero hx₀
      ((AbelianVariety.Points.overMkIdAddEquiv (jacobian (X ↘ Spec (.of k)))).symm
        (Additive.ofMul (basePoint hx₀ (𝟙_ (Over (Spec (.of k)))) ≫
          abelJacobi (X ↘ Spec (.of k)) hx₀
            (jacobianRepresentableBy (X ↘ Spec (.of k)))))) = 0 := by
  rw [← map_zero (jacobianPointsAddEquivPicZero hx₀)]
  congr 1
  apply (AbelianVariety.Points.overMkIdAddEquiv _).injective
  rw [AddEquiv.apply_symm_apply, map_zero]
  apply Additive.toMul.injective
  apply (jacobianToPicardComponentMulEquiv (k := k) (X := X)).injective
  rw [toMul_ofMul, toMul_zero, map_one]
  apply (picardComponentZeroHomMulEquiv (X ↘ Spec (.of k)) _).injective
  rw [map_one]
  apply Multiplicative.toAdd.injective
  rw [picardComponentZeroHomMulEquiv_toAdd]
  change (picardComponentZeroRepresentableBy (X ↘ Spec (.of k))).homEquiv
    ((basePoint hx₀ (𝟙_ (Over (Spec (.of k)))) ≫
      abelJacobi (X ↘ Spec (.of k)) hx₀ (jacobianRepresentableBy _)) ≫
        eqToHom (jacobian_toOver _)) = _
  rw [← jacobianRepresentableBy_homEquiv, homEquiv_basePoint_comp_abelJacobi]
  -- The unit of AddCommGrpCat.toCommGrp.obj M is Multiplicative.ofAdd 0.
  rfl

end Group

end

end TauCeti.AlgebraicGeometry
