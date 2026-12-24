/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place.PointSections
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.Curves.Restrict
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# The algebraic and geometric point maps of a Weierstrass isogeny

An isogeny `φ` of elliptic Weierstrass curves over a field acts on rational points and gives a
morphism of smooth projective models. The two actions agree.

* `TauCeti.Isogeny.projModelPointsEquiv_symm_comp_toProjModelHom`: the morphism of projective
  models sends the section of a point `P` to the section of its image under `φ`.
* `TauCeti.Isogeny.mem_ker_iff_projModelSection_comp_eq_zero`: `P` lies in the kernel of `φ`
  exactly when the morphism sends its section to the zero section.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve.Affine

universe u

attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace TauCeti.Isogeny

variable {K : Type u} [Field K] [DecidableEq K] {W V : WeierstrassCurve K} [W.IsElliptic]
  [V.IsElliptic]

/-- The morphism of projective models sends the codimension-one point of a Weierstrass point
to the codimension-one point of its image under the algebraic isogeny. -/
theorem toProjModelHom_apply_projModelDegreeOnePoint (φ : Isogeny W.toAffine V.toAffine)
    (P : W.toAffine.Point) :
    φ.toProjModelHom.hom ((W.projModelDegreeOnePoint P).val : W.projModel) =
      ((V.projModelDegreeOnePoint ((Hom.ofIsogeny φ).pointMap P)).val : V.projModel) := by
  let Q := (Hom.ofIsogeny φ).pointMap P
  apply (RegularProperCurveCat.hom_apply_eq_iff_isEquiv_comap φ.toProjModelHom
    (W.projModelDegreeOnePoint P).val (V.projModelDegreeOnePoint Q).val).mpr
  rw [WeierstrassCurve.valuation_toPlace_projModelDegreeOnePoint,
    WeierstrassCurve.valuation_toPlace_projModelDegreeOnePoint]
  have h := (Hom.isEquiv_comap_pointMap_ofIsogeny φ P).comap
    (V.projModelFunctionFieldEquiv : V.projModel.functionField →+* _)
  convert h using 1
  ext z
  simp only [Valuation.comap_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
  change (W.toAffine.pointEquivDegreeOnePlace P).val.valuation
      (W.projModelFunctionFieldEquiv (φ.toProjModelHom.hom.functionFieldAlgHom K z)) = _
  rw [Scheme.Hom.functionFieldAlgHom_apply]
  simpa only [RingEquiv.symm_apply_apply] using congrArg
    (fun a ↦ (W.toAffine.pointEquivDegreeOnePlace P).val.valuation a)
    (φ.projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom
      (V.projModelFunctionFieldEquiv z))

/-- Evaluation on rational sections commutes with passing from an algebraic isogeny to its
morphism of smooth projective Weierstrass models. -/
theorem projModelPointsEquiv_symm_comp_toProjModelHom (φ : Isogeny W.toAffine V.toAffine)
    (P : W.toAffine.Point) :
    (W.projModelPointsEquiv.symm P).val ≫ φ.toProjModelHom.hom =
      (V.projModelPointsEquiv.symm ((Hom.ofIsogeny φ).pointMap P)).val := by
  have hf : φ.toProjModelHom.hom ≫ V.projModelOver = W.projModelOver := by
    rw [← WeierstrassCurve.over_projModel, comp_over, WeierstrassCurve.over_projModel]
  have h : ((W.projModelPointsEquiv.symm P).val ≫ φ.toProjModelHom.hom) ≫ V.projModelOver =
      𝟙 _ := by
    rw [Category.assoc, hf]
    exact (W.projModelPointsEquiv.symm P).property
  have he := comp_eq_comp_iff_of_section h
    (V.projModelPointsEquiv.symm ((Hom.ofIsogeny φ).pointMap P)).property
    (𝟙 _) (IsLocalRing.closedPoint K)
  rw [Category.id_comp, Category.id_comp] at he
  apply he.mpr
  rw [show (𝟙 (Spec (.of K))) (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint K from
    Subsingleton.elim _ _]
  change φ.toProjModelHom.hom ((W.projModelPointsEquiv.symm P).val (IsLocalRing.closedPoint K)) = _
  simpa only [WeierstrassCurve.projModelDegreeOnePoint_eq_section] using
    φ.toProjModelHom_apply_projModelDegreeOnePoint P

/-- The algebraic kernel of an isogeny consists of the rational points whose sections are sent to
the zero section by the morphism of projective models. -/
theorem mem_ker_iff_projModelSection_comp_eq_zero (φ : Isogeny W.toAffine V.toAffine)
    (P : W.toAffine.Point) :
    Point.equivBaseChangeSelf _ P ∈ φ.ker ↔
      (W.projModelPointsEquiv.symm P).val ≫ φ.toProjModelHom.hom = V.projModelZero := by
  rw [φ.mem_ker_iff_pointMap_eq_zero, φ.projModelPointsEquiv_symm_comp_toProjModelHom]
  have h : V.projModelPointsEquiv.symm 0 = ⟨V.projModelZero, by simp⟩ :=
    V.projModelPointsEquiv.symm_apply_eq.mpr V.projModelPointsEquiv_projModelZero.symm
  rw [← V.projModelPointsEquiv.symm.injective.eq_iff]
  exact ⟨fun he ↦ congrArg Subtype.val (he.trans h),
    fun he ↦ (Subtype.ext he).trans h.symm⟩

end TauCeti.Isogeny
