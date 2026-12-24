/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BirationalGenusOne
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model

/-!
# The degree of the first affine coordinate of a Weierstrass model

The first affine coordinate has degree two also on a singular cubic. A morphism from a smooth
proper genus-one curve for which this coordinate pulls back with degree at most two is therefore
birational and identifies the two curves.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

universe u

namespace WeierstrassCurve

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {k : Type u} [Field k] (W : WeierstrassCurve k)

/-- A field embedding of the cubic function field is onto if its first affine coordinate
has degree at most two in the target function field. -/
theorem surjective_functionFieldHom_of_finrank_adjoin_genericX_le_two
    {F : Type*} [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (φ : W.toAffine.FunctionField →ₐ[k] F)
    (h : Module.finrank k⟮φ W.toAffine.genericX⟯ F ≤ 2) : Function.Surjective φ := by
  let x := W.toAffine.genericX
  have hx := (Place.isWeierstrassCoordinates_infinity W).finrank_adjoin_x_eq_two
    W.toAffine.isFunctionField Place.degree_infinity
  have hu : Transcendental k (φ x) :=
    (not_congr (isAlgebraic_algHom_iff φ φ.injective)).mpr W.toAffine.transcendental_genericX
  have := hF.finiteDimensional_adjoin hu
  have hpos := Module.finrank_pos (R := k⟮φ x⟯) (M := F)
  let e := φ.equivFieldRange
  have he := e.finrank_adjoin_apply x
  have ht := IntermediateField.finrank_adjoin_simple_algebraMap (F := k) (L := F) (e x)
  change Module.finrank k⟮φ x⟯ F = _ at ht
  rw [he, hx] at ht
  apply AlgHom.fieldRange_eq_top.mp
  apply IntermediateField.finrank_eq_one_iff_eq_top.mp
  change Module.finrank k⟮φ x⟯ F ≤ 2 at h
  omega

/-- In a homogeneous presentation of the image of the generic point, the pullback of the
affine coordinate of the cubic is the ratio of its first and third coordinates. -/
theorem functionFieldAlgHom_genericX_mul_of_genericPoint
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    (f : X ⟶ W.projModel) [IsDominant f] [f.IsOver (Spec (.of k))]
    (g : k →+* X.functionField) {P : Fin 3 → X.functionField}
    (hP : (W.toProjective.map g).Equation P) (hi : IsUnit (P 2))
    (h : X.fromSpecStalk (genericPoint X) ≫ f = W.projModelPoint g hP hi) :
    f.functionFieldAlgHom k (W.projModelFunctionFieldBaseAlgEquiv.symm W.toAffine.genericX) *
      P 2 = P 0 := by
  let φ := (f.functionFieldAlgHom k).comp W.projModelFunctionFieldBaseAlgEquiv.symm.toAlgHom
  let ρ := CommRingCat.ofHom (W.projModelFunctionFieldEquiv : W.projModel.functionField →+*
    W.toAffine.FunctionField)
  have hρ : ρ ≫ CommRingCat.ofHom φ.toRingHom = f.functionFieldMap := by
    ext z
    change φ (W.projModelFunctionFieldEquiv z) = f.functionFieldMap z
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      projModelFunctionFieldBaseAlgEquiv_symm_apply, RingEquiv.symm_apply_apply,
      Scheme.Hom.functionFieldAlgHom_apply]
  have hh := congrArg (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ·)
    W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk
  rw [← Category.assoc, ← Spec.map_comp, show _ = f.functionFieldMap from hρ,
    f.SpecMap_functionFieldMap_fromSpecStalk, h, W.SpecMap_projModelPoint] at hh
  obtain ⟨_, u, hu⟩ := W.projModelPoint_eq_projModelPoint_iff.mp hh
  have h0 : P 0 = (u : X.functionField) * φ W.toAffine.genericX := by
    simpa [Function.comp_def, Units.smul_def] using congrFun hu 0
  have h2 : P 2 = (u : X.functionField) := by
    simpa [Function.comp_def, Units.smul_def] using congrFun hu 2
  change φ W.toAffine.genericX * P 2 = P 0
  rw [h0, h2, mul_comm]

attribute [local instance] finiteDimensional_cohomology_one_trivial_of_smooth

/-- On a smooth proper genus-one curve over a perfect field, the pullback degree of the first
affine coordinate detects a Weierstrass isomorphism. -/
theorem isElliptic_and_isIso_of_finrank_adjoin_genericX_le_two [PerfectField k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (f : X ⟶ W.projModel) [f.IsOver (Spec (.of k))] [IsDominant f] (hg : X.genus k = 1)
    (h : Module.finrank k⟮f.functionFieldAlgHom k
      (W.projModelFunctionFieldBaseAlgEquiv.symm W.toAffine.genericX)⟯ X.functionField ≤ 2) :
    W.IsElliptic ∧ IsIso f := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := Scheme.IsCurveOver.of_smooth k X
  let φ := (f.functionFieldAlgHom k).comp W.projModelFunctionFieldBaseAlgEquiv.symm.toAlgHom
  have hs := W.surjective_functionFieldHom_of_finrank_adjoin_genericX_le_two
    Scheme.IsCurveOver.isFunctionField φ h
  apply W.isElliptic_and_isIso_of_degree_one f hg
  rw [Scheme.RationalMap.topologicalDegree_eq_one_iff_surjective,
    Scheme.Hom.functionFieldMap_toRationalMap]
  intro y
  obtain ⟨z, hz⟩ := hs y
  exact ⟨_, (f.functionFieldAlgHom_apply k _).symm.trans hz⟩

end WeierstrassCurve
