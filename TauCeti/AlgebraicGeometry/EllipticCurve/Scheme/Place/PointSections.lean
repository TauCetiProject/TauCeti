/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Place
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Rational sections and the centres of their point valuations
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve.Affine

universe u

attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The valuation on the function field at the projective point is the transported valuation
of the corresponding affine Weierstrass point. -/
theorem valuation_toPlace_projModelDegreeOnePoint (P : W.toAffine.Point) :
    (W.projModel.toPlace (k := K) ((W.projModelDegreeOnePoint P).val : W.projModel)).valuation =
      (W.toAffine.pointEquivDegreeOnePlace P).val.valuation.comap
        (W.projModelFunctionFieldEquiv : W.projModel.functionField →+* _) := by
  have h : W.projModelCodimensionOnePointEquivPlace (W.projModelDegreeOnePoint P).val =
      (W.toAffine.pointEquivDegreeOnePlace P).val := by
    cases P with
    | zero =>
      rw [coe_projModelDegreeOnePoint_zero,
        projModelCodimensionOnePointEquivPlace_projModelZeroPoint,
        coe_pointEquivDegreeOnePlace_zero]
    | some x y h =>
      rw [coe_projModelDegreeOnePoint_some, Equiv.apply_symm_apply,
        coe_pointEquivDegreeOnePlace_some]
  rw [projModelCodimensionOnePointEquivPlace_apply] at h
  ext z
  have hz := congrArg (fun v ↦ Place.valuation v (W.projModelFunctionFieldEquiv z)) h
  simpa only [Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply, Valuation.comap_apply,
    RingHom.coe_coe] using hz

private def affinePointOver {R : Type u} [CommRing R] (g : K →+* R) {x y : R}
    (h : (W.map g).toAffine.Equation x y) : Spec (.of R) ⟶ W.projModel :=
  W.projModelPoint g (P := ![x, y, 1]) ((Projective.equation_some x y).mpr h)
    (i := 2) (by simp)

omit [W.IsElliptic] in
private theorem SpecMap_affinePointOver {R T : Type u} [CommRing R] [CommRing T]
    (g : K →+* R) {x y : R} (h : (W.map g).toAffine.Equation x y) (f : R →+* T) :
    Spec.map (CommRingCat.ofHom f) ≫ W.affinePointOver g h =
      W.affinePointOver (f.comp g) (x := f x) (y := f y)
        (by simpa only [map_map] using h.map f) := by
  unfold affinePointOver
  erw [SpecMap_projModelPoint]
  apply projModelPoint_eq_projModelPoint_iff.mpr
  refine ⟨rfl, 1, ?_⟩
  ext i
  fin_cases i <;> simp

private abbrev stalkToAffineFunctionField (z : W.projModel) :
    W.projModel.presheaf.stalk z →ₐ[K] W.toAffine.FunctionField :=
  { W.projModelFunctionFieldEquiv.toRingHom.comp
      (algebraMap (W.projModel.presheaf.stalk z) W.projModel.functionField) with
    commutes' k := by
      change W.projModelFunctionFieldEquiv
        (algebraMap (W.projModel.presheaf.stalk z) W.projModel.functionField
          (algebraMap K (W.projModel.presheaf.stalk z) k)) = _
      rw [← IsScalarTower.algebraMap_apply]
      exact W.projModelFunctionFieldEquiv_baseRingToFunctionField k }

omit [W.IsElliptic] in
/-- In affine Weierstrass coordinates the generic point of a stalk is the generic affine point. -/
private theorem SpecMap_stalkToAffineFunctionField_fromSpecStalk (z : W.projModel) :
    Spec.map (CommRingCat.ofHom (W.stalkToAffineFunctionField z).toRingHom) ≫
      W.projModel.fromSpecStalk z =
      W.affinePointOver (algebraMap K W.toAffine.FunctionField) (equation_genericX_genericY _) := by
  let R := W.projModel.presheaf.stalk z
  have hloc :
      Spec.map (CommRingCat.ofHom (algebraMap R W.projModel.functionField)) ≫
          W.projModel.fromSpecStalk z =
        W.projModel.fromSpecStalk (genericPoint W.projModel) :=
    W.projModel.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec _).specializes trivial)
  change Spec.map (CommRingCat.ofHom (algebraMap R W.projModel.functionField) ≫
    CommRingCat.ofHom W.projModelFunctionFieldEquiv.toRingHom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, hloc]
  exact W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk

section AffinePoint

variable {x y : K} (h : W.toAffine.Nonsingular x y)

/-- At an affine point place, the generic coordinates extend across its valuation ring. -/
private theorem exists_affinePointOver_stalk :
    let z := (W.projModelDegreeOnePoint (.some x y h)).val
    let R := W.projModel.presheaf.stalk (z : W.projModel)
    let e := W.stalkToAffineFunctionField (z : W.projModel)
    ∃ (X Y : R) (hXY : (W.map (algebraMap K R)).toAffine.Equation X Y),
      e X = genericX W.toAffine ∧ e Y = genericY W.toAffine ∧
      W.projModel.fromSpecStalk z.val = W.affinePointOver (algebraMap K R) hXY := by
  intro z R e
  have hI (a : W.toAffine.CoordinateRing) :
      ∃ c : R, e c = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a := by
    apply (W.mem_integers_projModelCodimensionOnePointEquivPlace_iff z _).mp
    simp only [z, coe_projModelDegreeOnePoint_some, Equiv.apply_symm_apply]
    exact Place.algebraMap_mem_integers_ofPrime K _ _ a
  obtain ⟨X, hX⟩ := hI (CoordinateRing.mk W.toAffine (Polynomial.C Polynomial.X))
  obtain ⟨Y, hY⟩ := hI (CoordinateRing.mk W.toAffine Polynomial.X)
  rw [← genericX_def] at hX
  rw [← genericY_def] at hY
  have hei : Function.Injective e := W.projModelFunctionFieldEquiv.injective.comp
    (IsFractionRing.injective R W.projModel.functionField)
  have hb : e.toRingHom.comp (algebraMap K R) = algebraMap K W.toAffine.FunctionField :=
    e.comp_algebraMap
  have hXY : (W.map (algebraMap K R)).toAffine.Equation X Y := by
    apply ((W.map (algebraMap K R)).toAffine.map_equation hei X Y).mp
    change ((W.map (algebraMap K R)).map e.toRingHom).toAffine.Equation (e X) (e Y)
    rw [map_map, hb, hX, hY]
    exact equation_genericX_genericY W.toAffine
  refine ⟨X, Y, hXY, hX, hY, ?_⟩
  have hd : IsDominant (Spec.map (CommRingCat.ofHom e.toRingHom) :
      Spec (.of W.toAffine.FunctionField) ⟶ Spec R) :=
    ⟨RingHom.denseRange_comap_of_injective e.toRingHom hei⟩
  refine @ext_of_isDominant_of_isSeparated _ _ _ _ _ _ _ W.projModelOver _ ?_ _ hd ?_
  · erw [← over_projModel, Scheme.fromSpecStalk_comp_over, over_projModel, affinePointOver,
      projModelPoint_projModelOver]
  · erw [W.SpecMap_stalkToAffineFunctionField_fromSpecStalk, SpecMap_affinePointOver]
    congr 1
    · exact hb.symm
    · exact hX.symm
    · exact hY.symm

/-- Equality of residues follows from the valuation at the marked affine point. -/
private theorem residue_eq_of_pointPlace_valuation_sub_lt_one :
    let z := (W.projModelDegreeOnePoint (.some x y h)).val
    let R := W.projModel.presheaf.stalk (z : W.projModel)
    let e := W.stalkToAffineFunctionField (z : W.projModel)
    ∀ {c : R} {a : K}, (W.toAffine.pointEquivDegreeOnePlace (.some x y h)).val.valuation
      (e c - algebraMap K W.toAffine.FunctionField a) < 1 →
      IsLocalRing.residue R c = IsLocalRing.residue R (algebraMap K R a) := by
  intro z R e c a hv
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply ((IsDiscreteValuationRing.maximalIdeal R).valuation_lt_one_iff_mem
    (K := W.projModel.functionField) _).mp
  rw [← Scheme.toPlace_valuation (k := K) W.projModel z.val,
    W.valuation_toPlace_projModelDegreeOnePoint, Valuation.comap_apply]
  change (W.toAffine.pointEquivDegreeOnePlace (.some x y h)).val.valuation
    (e (c - algebraMap K R a)) < 1
  rwa [map_sub, e.commutes]

/-- The closed fibre of the valuation ring section is the marked affine point. -/
private theorem SpecMap_residue_fromSpecStalk_affinePoint :
    let z := (W.projModelDegreeOnePoint (.some x y h)).val
    let R := W.projModel.presheaf.stalk (z : W.projModel)
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ W.projModel.fromSpecStalk z.val =
      Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp (algebraMap K R))) ≫
        W.projModelAffinePoint h.1 := by
  intro z R
  obtain ⟨X, Y, hXY, hX, hY, hl⟩ := W.exists_affinePointOver_stalk h
  have hXr := W.residue_eq_of_pointPlace_valuation_sub_lt_one h (c := X) (a := x) (by
    rw [hX, coe_pointEquivDegreeOnePlace_some]
    exact valuation_pointPlace_genericX_sub_lt_one W.toAffine h.1)
  have hYr := W.residue_eq_of_pointPlace_valuation_sub_lt_one h (c := Y) (a := y) (by
    rw [hY, coe_pointEquivDegreeOnePlace_some]
    exact valuation_pointPlace_genericY_sub_lt_one W.toAffine h.1)
  rw [hl, SpecMap_affinePointOver]
  have ha : W.projModelAffinePoint h.1 = W.affinePointOver (RingHom.id K) h.1 :=
    W.projModelAffinePoint_def h.1
  rw [ha]
  erw [SpecMap_affinePointOver, RingHom.comp_id]
  congr 1

/-- The centre of the affine point place is the image of the rational section with those
coordinates on the projective Weierstrass model. -/
theorem projModelDegreeOnePoint_some_eq_affinePoint :
    ((W.projModelDegreeOnePoint (.some x y h)).val : W.projModel) =
      W.projModelAffinePoint h.1 (IsLocalRing.closedPoint K) := by
  let z := (W.projModelDegreeOnePoint (.some x y h)).val
  let R := W.projModel.presheaf.stalk (z : W.projModel)
  have hc := congrArg (fun f : Spec (.of (IsLocalRing.ResidueField R)) ⟶ W.projModel ↦
    f (IsLocalRing.closedPoint _)) (W.SpecMap_residue_fromSpecStalk_affinePoint h)
  change W.projModel.fromSpecStalk z.val
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) (IsLocalRing.closedPoint _)) =
      W.projModelAffinePoint h.1 (Spec.map _ (IsLocalRing.closedPoint _)) at hc
  have hv : Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
      (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)) = IsLocalRing.closedPoint R :=
    IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  rw [hv, Scheme.fromSpecStalk_closedPoint] at hc
  exact hc.trans (congrArg (W.projModelAffinePoint h.1).base (Subsingleton.elim _ _))

end AffinePoint

/-- The degree-one place of a point has its centre at the image of the corresponding section. -/
theorem projModelDegreeOnePoint_eq_section (P : W.toAffine.Point) :
    ((W.projModelDegreeOnePoint P).val : W.projModel) =
      (W.projModelPointsEquiv.symm P).val (IsLocalRing.closedPoint K) := by
  cases P with
  | zero =>
    rw [coe_projModelDegreeOnePoint_zero, coe_projModelZeroPoint]
    have h := W.projModelPointsEquiv.symm_apply_eq.mpr W.projModelPointsEquiv_projModelZero.symm
    erw [h]
  | some x y h =>
    rw [projModelDegreeOnePoint_some_eq_affinePoint]
    have he := W.projModelPointsEquiv.symm_apply_eq.mpr
      (W.projModelPointsEquiv_projModelAffinePoint h).symm
    rw [he]

end WeierstrassCurve
