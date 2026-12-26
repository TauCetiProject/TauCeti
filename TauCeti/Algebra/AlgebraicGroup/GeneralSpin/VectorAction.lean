/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CliffordGroup.VectorAction
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.Nondegenerate

/-!
# The vector action `ρ : GSpin(q) ⟶ SO(q)` as a morphism of group schemes

Let `q` be a quadratic form on `R^n`, over any commutative ring `R`, and let `b` be a basis of its
Clifford algebra. The group scheme `GSpin(q)` acts on the vectors by conjugation,
`ι(ρ(g) v) = g ι(v) g⁻¹`. This file constructs the morphism of group schemes
`ρ : GSpin(q) ⟶ O(q)`, the restriction of the vector action of `GPin(q)`, and shows that it has
determinant one, so that it factors through the closed subgroup scheme `ker(det) ⊆ O(q)`
(`TauCeti.QuadraticOrthogonal.detKernelGroupScheme`). Both hold for every quadratic form.

For `q` nondegenerate of odd rank, or with `2` invertible, `ker(det)` is `SO(q)`. For `q`
nondegenerate of even rank, `SO(q)` is the kernel of the Dickson invariant, and the factorization of
`ρ` through it is in `TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Dickson`.

## Main declarations

* `TauCeti.GeneralSpin.toGeneralPinMap`: the coordinate morphism of the closed immersion
  `GSpin(q) ⟶ GPin(q)`.
* `TauCeti.GeneralSpin.vectorActionMap`, `TauCeti.GeneralSpin.vectorAction`: the vector action
  `ρ : GSpin(q) ⟶ O(q)`.
* `TauCeti.GeneralSpin.pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap`,
  `TauCeti.GeneralSpin.ι_mulVec_toConv_comp_vectorActionMap`: its description on points.
* `TauCeti.GeneralSpin.det_toConv_comp_vectorActionMap`: `ρ(g)` has determinant one.
* `TauCeti.GeneralSpin.detKernelVectorAction`: the vector action as a morphism
  `GSpin(q) ⟶ ker(det)`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the special Clifford group scheme and
  its action on the vectors through the special orthogonal group scheme.
-/

public section

open CategoryTheory CliffordAlgebra WithConv Matrix
open QuadraticForm (baseChangeForm)

namespace TauCeti.GeneralSpin

universe u w w'

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- **Naturality of the points identification of `GSpin(q)`**: changing the value algebra along
`φ : A → B` applies `CliffordAlgebra.baseChangeFormMap q φ : C(q_A) → C(q_B)`. -/
theorem pointsMulEquiv_mapValue {A : Type w} [CommRing A] [Algebra R A] {B : Type w'} [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    (pointsMulEquiv b B (AlgHom.mapValue (H := coordinateHopfAlgebra b) φ p) :
        (CliffordAlgebra (baseChangeForm q B))ˣ) =
      Units.map (baseChangeFormMap q φ : CliffordAlgebra (baseChangeForm q A) →*
        CliffordAlgebra (baseChangeForm q B)) (pointsMulEquiv b A p) := by
  rw [coe_pointsMulEquiv_mapValue, CliffordGroup.unitsEquiv_map_unitsEquiv_symm]

/-! ### The inclusion into `GPin(q)` in coordinates -/

/-- The coordinate morphism `O(GPin(q)) ⟶ O(GSpin(q))` of the closed immersion
`TauCeti.GeneralSpin.toGeneralPin`. -/
noncomputable def toGeneralPinMap :
    GeneralPin.coordinateHopfAlgebra b ⟶ coordinateHopfAlgebra b :=
  CommHopfAlgCat.quotientMapOfLe _
    (GeneralPin.definingHopfIdeal_le_generalSpin_definingHopfIdeal b)

/-- The closed immersion `GSpin(q) ⟶ GPin(q)` is the image under `hopfSpec` of its coordinate
morphism. -/
theorem toGeneralPin_eq_map_toGeneralPinMap :
    toGeneralPin b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (toGeneralPinMap b).op := by
  rw [toGeneralPin_def, CommHopfAlgCat.quotientSpecMapOfLe_def]
  rfl

/-- **On points, `toGeneralPinMap` is the inclusion `GSpin(q_A) ⊆ GPin(q_A)`.** -/
theorem generalPin_pointsMulEquiv_toConv_comp_toGeneralPinMap {A : Type w} [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    GeneralPin.pointsMulEquiv b A
        (toConv (p.ofConv.comp ((toGeneralPinMap b).hom :
          GeneralPin.coordinateHopfAlgebra b →ₐ[R] coordinateHopfAlgebra b))) =
      Subgroup.inclusion (specialCliffordGroup_le_cliffordGroup _) (pointsMulEquiv b A p) := by
  refine Subtype.ext ?_
  have h := coe_generalPin_pointsMulEquiv_quotientMapOfLe b p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  exact h

/-! ### The vector action -/

/-- **The coordinate morphism `O(O(q)) ⟶ O(GSpin(q))`** of the vector action. -/
noncomputable def vectorActionMap :
    QuadraticOrthogonal.coordinateHopfAlgebra R n q ⟶ coordinateHopfAlgebra b :=
  GeneralPin.vectorActionMap b ≫ toGeneralPinMap b

/-- The coordinate morphism of the vector action of `GSpin(q)` is that of `GPin(q)` followed by the
restriction to `GSpin(q)`. -/
theorem vectorActionMap_def :
    vectorActionMap b = GeneralPin.vectorActionMap b ≫ toGeneralPinMap b := by
  unfold vectorActionMap
  rfl

/-- **The vector action `ρ : GSpin(q) ⟶ O(q)`**, a morphism of group schemes over `R`. -/
noncomputable def vectorAction : groupScheme b ⟶ QuadraticOrthogonal.groupScheme R n q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (vectorActionMap b).op

/-- The vector action is the image under `hopfSpec` of its coordinate morphism. -/
theorem vectorAction_def :
    vectorAction b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (vectorActionMap b).op := by
  unfold vectorAction
  rfl

/-- The vector action of `GSpin(q)` is the restriction of that of `GPin(q)`. -/
@[reassoc (attr := simp)]
theorem toGeneralPin_comp_vectorAction :
    toGeneralPin b ≫ GeneralPin.vectorAction b = vectorAction b := by
  rw [toGeneralPin_eq_map_toGeneralPinMap, GeneralPin.vectorAction_def, vectorAction_def,
    vectorActionMap_def, op_comp, Functor.map_comp]

section Points

variable {A : Type w} [CommRing A] [Algebra R A]
  (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A))

/-- **The vector action on points** with values in an `R`-algebra in any universe is
`CliffordAlgebra.cliffordGroupToOrthogonal` for the form `q_A`. -/
theorem pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap :
    QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A
        (toConv (p.ofConv.comp ((vectorActionMap b).hom :
          QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b))) =
      cliffordGroupToOrthogonal (baseChangeForm q A) (ι_injective_of_projective _)
        (algebraMap_injective_of_projective _)
        (Subgroup.inclusion (specialCliffordGroup_le_cliffordGroup _) (pointsMulEquiv b A p)) := by
  rw [← generalPin_pointsMulEquiv_toConv_comp_toGeneralPinMap,
    ← GeneralPin.pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap, vectorActionMap_def]
  rfl

/-- **The matrix of `ρ(g)` acts by conjugation**: `ι(ρ(g) v) = g ι(v) g⁻¹`. -/
theorem ι_mulVec_toConv_comp_vectorActionMap (v : Fin n → A) :
    ι (baseChangeForm q A)
        (((QuadraticOrthogonal.pointsMulEquiv R n q A
          (toConv (p.ofConv.comp ((vectorActionMap b).hom :
            QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b))) :
              GL (Fin n) A) : Matrix (Fin n) (Fin n) A) *ᵥ v) =
      ((pointsMulEquiv b A p : (CliffordAlgebra (baseChangeForm q A))ˣ) :
          CliffordAlgebra (baseChangeForm q A)) * ι (baseChangeForm q A) v *
        ((pointsMulEquiv b A p : (CliffordAlgebra (baseChangeForm q A))ˣ)⁻¹ :
          (CliffordAlgebra (baseChangeForm q A))ˣ) := by
  rw [← QuadraticOrthogonal.pointsMulEquivOrthogonalGroup_apply,
    pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap, ι_cliffordGroupToOrthogonal_apply,
    Subgroup.coe_inclusion, involute_eq_of_mem_even
      (mem_specialCliffordGroup_iff.mp (pointsMulEquiv b A p).property).2]

/-- **The vector action of `GSpin(q)` has determinant one**, for every quadratic form. -/
@[simp]
theorem det_toConv_comp_vectorActionMap :
    ((QuadraticOrthogonal.pointsMulEquiv R n q A
      (toConv (p.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b))) :
          GL (Fin n) A) : Matrix (Fin n) (Fin n) A).det = 1 := by
  have h := det_cliffordGroupToOrthogonal_of_mem_even
    (ι_injective_of_projective (baseChangeForm q A)) (algebraMap_injective_of_projective _)
    (x := Subgroup.inclusion (specialCliffordGroup_le_cliffordGroup _) (pointsMulEquiv b A p))
    (mem_specialCliffordGroup_iff.mp (pointsMulEquiv b A p).property).2
  rw [← pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap] at h
  rw [← Matrix.det_mulVecLin, ← h]
  exact congrArg LinearMap.det <| LinearMap.ext fun v ↦
    (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup_apply _ v).symm

end Points

/-! ### The factorization through `ker(det)` -/

private theorem detKernelHopfIdeal_toIdeal_le_ker :
    (QuadraticOrthogonal.detKernelHopfIdeal R n q).toIdeal ≤
      RingHom.ker ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.definingHopfIdeal R n q) ≫
          vectorActionMap b).hom.toAlgHom.toRingHom) := by
  -- the generic point of `GSpin(q)` acts by a matrix which preserves `q` and has determinant one
  set g := toConv (AlgHom.id R (coordinateHopfAlgebra b))
  set p : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R (coordinateHopfAlgebra b)) :=
    toConv (g.ofConv.comp ((vectorActionMap b).hom :
      QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b))
  have h : GeneralLinear.pointsMulEquiv n
      (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.definingHopfIdeal R n q) _ p) ∈
      GeneralLinear.hopfIdealPointsSubgroup n (QuadraticOrthogonal.detKernelHopfIdeal R n q)
        (coordinateHopfAlgebra b) := by
    rw [QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal,
      QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff, QuadraticOrthogonal.pointsMulEquiv_coe]
    exact ⟨Subtype.property _, det_toConv_comp_vectorActionMap b g⟩
  rw [GeneralLinear.mem_hopfIdealPointsSubgroup_iff, MulEquiv.symm_apply_apply] at h
  intro x hx
  have h' := h x (HopfIdeal.mem_toIdeal.mp hx)
  rw [CommHopfAlgCat.quotientPointsHom_apply] at h'
  exact h'

/-- The coordinate morphism of the vector action of `GSpin(q)` as a morphism to `ker(det)`. -/
noncomputable def detKernelVectorActionMap :
    QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R n q ⟶ coordinateHopfAlgebra b :=
  CommHopfAlgCat.liftQuotient _ _ (detKernelHopfIdeal_toIdeal_le_ker b)

/-- **The vector action `ρ : GSpin(q) ⟶ ker(det) ⊆ O(q)`**, for every quadratic form. For `q`
nondegenerate of odd rank, `ker(det)` is `SO(q)`. -/
noncomputable def detKernelVectorAction :
    groupScheme b ⟶ QuadraticOrthogonal.detKernelGroupScheme R n q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (detKernelVectorActionMap b).op

/-- The vector action to `ker(det)` is the image under `hopfSpec` of its coordinate morphism. -/
theorem detKernelVectorAction_def :
    detKernelVectorAction b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (detKernelVectorActionMap b).op := by
  unfold detKernelVectorAction
  rfl

/-- In coordinates, the vector action to `ker(det)` and that to `O(q)` agree on `GLₙ`. -/
@[reassoc]
theorem mkQuotient_comp_detKernelVectorActionMap :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.detKernelHopfIdeal R n q) ≫ detKernelVectorActionMap b =
      CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.definingHopfIdeal R n q) ≫ vectorActionMap b :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- **The vector action to `ker(det)` followed by the inclusion into `GLₙ`** is the vector action
to `O(q)` followed by the inclusion into `GLₙ`. -/
theorem detKernelVectorAction_comp_detKernelInclusion :
    detKernelVectorAction b ≫ QuadraticOrthogonal.detKernelInclusion R n q =
      vectorAction b ≫ QuadraticOrthogonal.inclusion R n q := by
  rw [detKernelVectorAction_def, vectorAction_def, QuadraticOrthogonal.detKernelInclusion_def,
    QuadraticOrthogonal.inclusion_def, GeneralLinear.hopfIdealInclusion_def,
    GeneralLinear.hopfIdealInclusion_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def]
  simp only [← Category.assoc, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_detKernelVectorActionMap]

end TauCeti.GeneralSpin
