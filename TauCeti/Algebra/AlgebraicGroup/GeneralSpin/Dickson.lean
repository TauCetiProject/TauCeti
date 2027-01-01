/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.VectorAction
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SpecialOrthogonal
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Dickson

/-!
# The vector action `ρ : GSpin(q) ⟶ SO(q)` in even rank

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, which is split over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`), over any commutative ring `R`. These are the nondegenerate
forms (`QuadraticForm.isFlatLocallySplit_iff_isDiscrNondegenerate`). The group scheme `SO(q)` is the
kernel of the Dickson invariant `O(q) ⟶ ℤ/2ℤ`
(`TauCeti.QuadraticOrthogonal.dicksonKernelGroupScheme`). This file shows that the vector action of
`GSpin(q)` has Dickson invariant `0`, and hence factors as `ρ : GSpin(q) ⟶ SO(q)`. In characteristic
two this is stronger than having determinant one.

## Main declarations

* `TauCeti.GeneralSpin.vectorActionMap_dicksonMap_delta_eq_zero`: the vector action has Dickson
  invariant `0`.
* `TauCeti.GeneralSpin.dicksonKernelVectorAction`: the vector action `ρ : GSpin(q) ⟶ SO(q)`.
* `TauCeti.GeneralSpin.dicksonKernelVectorAction_comp_dicksonKernelInclusion`: composed with the
  inclusion `SO(q) ⟶ O(q)` it is `TauCeti.GeneralSpin.vectorAction`.
* `TauCeti.GeneralSpin.mapDomain_dicksonKernelVectorActionMap_eq_one_iff`: it has the same kernel on
  points as the vector action to `O(q)`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.2 for the Dickson invariant and `SO(q)`, and
  §C.4 for the action of the special Clifford group scheme through `SO(q)`.
-/

public section

open CategoryTheory CliffordAlgebra WithConv Matrix
open QuadraticForm (baseChangeForm IsFlatLocallySplit IsSplitting isFlatLocallySplit_iff)
open scoped TensorProduct

namespace TauCeti.GeneralSpin

universe u w

variable {R : Type u} [CommRing R] {n N : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- Over an algebra which splits `q`, the vector action of `GSpin(q)` has Dickson invariant `0`. -/
private theorem vectorActionMap_dicksonMap_delta_eq_zero_of_isSplitting {A : Type w} [CommRing A]
    [Algebra R A] {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    (toConv (p.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q →ₐ[R]
          coordinateHopfAlgebra b))).ofConv
      ((QuadraticOrthogonal.dicksonMap hq).hom
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) = 0 := by
  rw [QuadraticOrthogonal.dicksonMap_delta_eq_splitEvenDickson hq hP]
  refine splitEvenDickson_eq_zero_of_isometryEquiv_of_forall_ι_eq_conj
    (hP.isometryEquiv.trans (splitFormIsometryEquiv A n)) (fun v ↦ ?_)
    (mem_specialCliffordGroup_iff.mp (pointsMulEquiv b A p).property).2
    (ι_mulVec_toConv_comp_vectorActionMap b p)
  rw [QuadraticOrthogonal.splitPointsMulEquiv_apply,
    QuadraticOrthogonal.coe_pointsMulEquiv_splitConj]
  simp only [QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.symm_apply_apply,
    QuadraticForm.IsSplitting.isometryEquiv_apply, Matrix.mulVec_mulVec]
  rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel_right, Matrix.GeneralLinearGroup.coe_mul]

/-- **The vector action of `GSpin(q)` has Dickson invariant `0`.** -/
@[simp]
theorem vectorActionMap_dicksonMap_delta_eq_zero {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    p.ofConv ((vectorActionMap b).hom ((QuadraticOrthogonal.dicksonMap hq).hom
      (ConstantGroup.delta R (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)))) = 0 := by
  -- check it over a faithfully flat extension of `A` which splits `q`
  obtain ⟨S, _, _, P, _, hP⟩ := isFlatLocallySplit_iff.mp hq
  let φ : A →ₐ[R] A ⊗[R] S := IsScalarTower.toAlgHom R A _
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective A (A ⊗[R] S)
  refine hφ ?_
  rw [map_zero]
  simpa only [ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom] using
    vectorActionMap_dicksonMap_delta_eq_zero_of_isSplitting hq b
      (hP.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S))
      (toConv (φ.comp p.ofConv))

private theorem dicksonKernelHopfIdeal_toIdeal_le_ker :
    (QuadraticOrthogonal.dicksonKernelHopfIdeal hq).toIdeal ≤
      RingHom.ker (vectorActionMap b).hom.toAlgHom.toRingHom := by
  -- the generic point of `GSpin(q)` acts with Dickson invariant `0`
  have h := (QuadraticOrthogonal.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff hq
    (toConv ((vectorActionMap b).hom : QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q →ₐ[R]
      coordinateHopfAlgebra b))).mpr <| by
    simpa only [ofConv_toConv, AlgHom.id_apply, BialgHom.coe_toAlgHom] using
      vectorActionMap_dicksonMap_delta_eq_zero hq b (toConv (AlgHom.id R _))
  rwa [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, ofConv_toConv] at h

/-- The coordinate morphism `O(SO(q)) ⟶ O(GSpin(q))` of the vector action. -/
noncomputable def dicksonKernelVectorActionMap :
    QuadraticOrthogonal.dicksonKernelCoordinateHopfAlgebra hq ⟶ coordinateHopfAlgebra b :=
  CommHopfAlgCat.liftQuotient _ _ (dicksonKernelHopfIdeal_toIdeal_le_ker hq b)

/-- **The vector action `ρ : GSpin(q) ⟶ SO(q)`** of a nondegenerate form of rank `2n ≥ 2`, a
morphism of group schemes over `R`. -/
noncomputable def dicksonKernelVectorAction :
    groupScheme b ⟶ QuadraticOrthogonal.dicksonKernelGroupScheme hq :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (dicksonKernelVectorActionMap hq b).op

/-- The vector action to `SO(q)` is the image under `hopfSpec` of its coordinate morphism. -/
theorem dicksonKernelVectorAction_def :
    dicksonKernelVectorAction hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
        (dicksonKernelVectorActionMap hq b).op := by
  unfold dicksonKernelVectorAction
  rfl

/-- In coordinates, the vector action to `SO(q)` is induced by that to `O(q)`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_dicksonKernelVectorActionMap :
    CommHopfAlgCat.mkQuotient (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q)
        (QuadraticOrthogonal.dicksonKernelHopfIdeal hq) ≫ dicksonKernelVectorActionMap hq b =
      vectorActionMap b :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- The vector actions to `SO(q)` and to `O(q)` have the same kernel on points. -/
theorem mapDomain_dicksonKernelVectorActionMap_eq_one_iff {A : Type w} [CommRing A]
    [Algebra R A] (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (dicksonKernelVectorActionMap hq b).hom y = 1 ↔
      BialgHom.mapDomain (vectorActionMap b).hom y = 1 :=
  CommHopfAlgCat.mapDomain_eq_one_iff_of_mkQuotient_comp_eq
    (mkQuotient_comp_dicksonKernelVectorActionMap hq b) y

/-- **The vector action to `SO(q)` followed by the inclusion `SO(q) ⟶ O(q)`** is the vector action
to `O(q)`. -/
@[reassoc (attr := simp)]
theorem dicksonKernelVectorAction_comp_dicksonKernelInclusion :
    dicksonKernelVectorAction hq b ≫ QuadraticOrthogonal.dicksonKernelInclusion hq =
      vectorAction b := by
  rw [dicksonKernelVectorAction_def, vectorAction_def,
    QuadraticOrthogonal.dicksonKernelInclusion_def, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_dicksonKernelVectorActionMap]

end TauCeti.GeneralSpin
