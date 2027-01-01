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

/-!
# The group of rational points of the Jacobian of a pointed curve

Let `X` be a smooth proper geometrically connected curve over a field `k` with a rational point
`x₀`. Through the fibre of `X` over the identity of `Spec k` (`identityFiberIso`), the `k`-points
of the degree-zero Picard component are the degree-zero line-bundle classes on `X` itself.
This identifies the group of `k`-points of the
Jacobian of `X` with `Pic⁰ X`; a `k`-point is read as a section over `𝟙_ (Over (Spec k))` through
`specSectionsMulEquiv`.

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

private theorem jacobianToPicardComponent_mul
    (φ ψ : 𝟙_ (Over (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver) :
    (φ * ψ) ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k))) =
      (φ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k)))) *
        (ψ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k)))) := by
  apply (picardComponentZeroRepresentableBy (X ↘ Spec (.of k))).homEquiv.injective
  rw [← jacobianRepresentableBy_homEquiv, jacobianRepresentableBy_homEquiv_mul,
    jacobianRepresentableBy_homEquiv, jacobianRepresentableBy_homEquiv,
    picardComponentZeroRepresentableBy_homEquiv_mul]

/-- Transport of sections of the Jacobian to morphisms into the degree-zero Picard component,
as a group isomorphism. -/
private def jacobianToPicardComponentMulEquiv :
    (𝟙_ (Over (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver) ≃*
      (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0) where
  toFun φ := φ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k)))
  invFun φ := φ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k))).symm
  left_inv φ := by simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  right_inv φ := by simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  map_mul' := jacobianToPicardComponent_mul

@[simp]
private theorem jacobianToPicardComponentMulEquiv_apply
    (φ : 𝟙_ (Over (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver) :
    jacobianToPicardComponentMulEquiv φ = φ ≫ eqToHom (jacobian_toOver (X ↘ Spec (.of k))) :=
  rfl

-- Both are needed to state `LineBundleClass.picZero k X`; no instance can derive them, since
-- `k` is not determined by `X`.
variable [IsIntegral X] [Fact (∀ y : X, Order.coheight y ≤ 1)]

private local instance : (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))).Over (Spec (.of k)) :=
  ⟨pullback.fst _ _⟩

private local instance :
    IsProper (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)) ↘ Spec (.of k)) :=
  inferInstanceAs (IsProper (pullback.fst (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))))

private local instance :
    Fact (∀ y : ↥(pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))), Order.coheight y ≤ 1) :=
  ⟨fun y ↦ by
    rw [← coheight_eq_of_isOpenImmersion
      (pullback.snd (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)))]
    exact coheight_le_of_relativeDimensionLE_of_field (X ↘ Spec (.of k)) _⟩

private local instance : (identityFiberIso (X ↘ Spec (.of k))).hom.IsOver (Spec (.of k)) :=
  ⟨identityFiberIso_hom_comp _⟩

private abbrev identityFiberZeroHom :=
  picardComponentZeroToLineBundleClassOfSection (X ↘ Spec (.of k)) (𝟙 _)
    (identityFiberPoint (X ↘ Spec (.of k)) hx₀) (identityFiberPoint_fst (X ↘ Spec (.of k)) hx₀)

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

omit [Fact (∀ y : X, Order.coheight y ≤ 1)] in
@[simp]
private theorem coe_fiberRangeAddEquiv (a : Additive (identityFiberZeroHom hx₀).range) :
    (fiberRangeAddEquiv hx₀ a :
        Additive (LineBundleClass (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k))))) =
      Additive.ofMul ((a.toMul : (identityFiberZeroHom hx₀).range) :
        LineBundleClass (pullback (𝟙 (Spec (.of k))) (X ↘ Spec (.of k)))) :=
  rfl

private def picardComponentZeroIdAddEquiv :
    Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0) ≃+
      LineBundleClass.picZero k X :=
  ((MulEquiv.toAdditive (MonoidHom.ofInjective
      (picardComponentZeroToLineBundleClassOfSection_injective (X ↘ Spec (.of k)) (𝟙 _)
        (identityFiberPoint (X ↘ Spec (.of k)) hx₀)
        (identityFiberPoint_fst (X ↘ Spec (.of k)) hx₀)))).trans
    (fiberRangeAddEquiv hx₀)).trans
      (LineBundleClass.picZeroPullbackAddEquiv (k := k)
        (identityFiberIso (X ↘ Spec (.of k)))).symm

private theorem coe_picardComponentZeroIdAddEquiv
    (φ : Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ picardComponent (X ↘ Spec (.of k)) 0)) :
    (picardComponentZeroIdAddEquiv hx₀ φ : Additive (LineBundleClass X)) =
      Additive.ofMul (LineBundleClass.pullback (identityFiberIso (X ↘ Spec (.of k))).inv
        (identityFiberZeroHom hx₀ φ.toMul)) := by
  rw [picardComponentZeroIdAddEquiv, AddEquiv.trans_apply,
    LineBundleClass.coe_picZeroPullbackAddEquiv_symm_apply, AddEquiv.trans_apply]
  simp [MonoidHom.ofInjective_apply, picardComponentZeroToLineBundleClassOfSection_apply]

/-- The `k`-points of an abelian variety as sections over the tensor unit. -/
private def pointsAddEquivSections :
    (jacobian (X ↘ Spec (.of k))).Points k ≃+
      Additive (𝟙_ (Over (Spec (.of k))) ⟶ (jacobian (X ↘ Spec (.of k))).toOver) :=
  (specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm.toAdditive

omit [IsIntegral X] [Fact (∀ y : X, Order.coheight y ≤ 1)] in
@[simp]
private theorem pointsAddEquivSections_apply (P : (jacobian (X ↘ Spec (.of k))).Points k) :
    pointsAddEquivSections P =
      Additive.ofMul ((specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm P.toMul) :=
  rfl

/-- **The rational points of the Jacobian of a pointed curve are its group `Pic⁰`.** Let `X` be a
smooth proper geometrically connected curve over `k` with a rational point `x₀`. This sends a
`k`-point of the Jacobian to the corresponding degree-zero line-bundle class on `X`; addition of
points becomes tensor product of line bundles. -/
def jacobianPointsAddEquivPicZero :
    (jacobian (X ↘ Spec (.of k))).Points k ≃+ LineBundleClass.picZero k X :=
  pointsAddEquivSections.trans <|
    (MulEquiv.toAdditive (jacobianToPicardComponentMulEquiv (k := k) (X := X))).trans
      (picardComponentZeroIdAddEquiv hx₀)

/-- The class assigned to a `k`-point of the Jacobian is the line-bundle class on `X` of the
corresponding point of the degree-zero Picard component. -/
@[simp]
theorem coe_jacobianPointsAddEquivPicZero
    (P : (jacobian (X ↘ Spec (.of k))).Points k) :
    (jacobianPointsAddEquivPicZero hx₀ P : Additive (LineBundleClass X)).toMul =
      LineBundleClass.pullback (identityFiberIso (X ↘ Spec (.of k))).inv
        (picardComponentEquivOfSection (X ↘ Spec (.of k)) (𝟙 _)
          (identityFiberPoint (X ↘ Spec (.of k)) hx₀)
          (identityFiberPoint_fst (X ↘ Spec (.of k)) hx₀) 0
          ((specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm P.toMul ≫
            eqToHom (jacobian_toOver (X ↘ Spec (.of k))))).val := by
  rw [jacobianPointsAddEquivPicZero, AddEquiv.trans_apply, AddEquiv.trans_apply,
    coe_picardComponentZeroIdAddEquiv, toMul_ofMul]
  simp [picardComponentZeroToLineBundleClassOfSection_apply]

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
            rw [coe_jacobianPointsAddEquivPicZero, ← identityFiberIso_hom,
              LineBundleClass.pullback_comp,
              Iso.hom_inv_id, LineBundleClass.pullback_id,
              relativePicardToFppfSheaf_app_mk_picardComponentEquivOfSection]
            exact ((picardComponentRepresentableBy (X ↘ Spec (.of k)) 0).homEquiv _).prop⟩ =
      (jacobianRepresentableBy (X ↘ Spec (.of k))).homEquiv
        ((specSectionsMulEquiv k (jacobian (X ↘ Spec (.of k))).toOver).symm P.toMul) := by
  rw [jacobianRepresentableBy_homEquiv, picardComponentZeroRepresentableBy_homEquiv]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [coe_jacobianPointsAddEquivPicZero, ← identityFiberIso_hom, LineBundleClass.pullback_comp,
    Iso.hom_inv_id, LineBundleClass.pullback_id,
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
      abelJacobi (X ↘ Spec (.of k)) hx₀ (jacobianRepresentableBy (X ↘ Spec (.of k))) = 1 := by
    apply (jacobianToPicardComponentMulEquiv (k := k) (X := X)).injective
    rw [map_one]
    apply (picardComponentZeroHomMulEquiv (X ↘ Spec (.of k)) _).injective
    rw [map_one]
    apply Multiplicative.toAdd.injective
    rw [picardComponentZeroHomMulEquiv_toAdd, jacobianToPicardComponentMulEquiv_apply]
    -- `homEquiv` is taken at `Over.mk (𝟙 _)`, which is `𝟙_ (Over _)` only up to unfolding the
    -- cartesian monoidal structure of `Over`; `change` restates it at `𝟙_ _` so that
    -- `jacobianRepresentableBy_homEquiv` applies.
    change (picardComponentZeroRepresentableBy (X ↘ Spec (.of k))).homEquiv
      ((basePoint hx₀ (𝟙_ (Over (Spec (.of k)))) ≫
        abelJacobi (X ↘ Spec (.of k)) hx₀ (jacobianRepresentableBy _)) ≫
          eqToHom (jacobian_toOver _)) = _
    rw [← jacobianRepresentableBy_homEquiv, homEquiv_basePoint_comp_abelJacobi]
    -- The unit of `AddCommGrpCat.toCommGrp.obj M` is `Multiplicative.ofAdd 0`.
    rfl
  rw [h]
  simp

end

end TauCeti.AlgebraicGeometry
