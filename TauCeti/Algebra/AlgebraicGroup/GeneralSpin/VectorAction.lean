/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CliffordGroup.VectorAction
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic

/-!
# The vector action `ρ : GSpin(q) ⟶ O(q)` and its factorization through `ker(det)`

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

* `TauCeti.GeneralSpin.vectorActionMap`, `TauCeti.GeneralSpin.vectorAction`: the vector action
  `ρ : GSpin(q) ⟶ O(q)`.
* `TauCeti.GeneralSpin.pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap`,
  `TauCeti.GeneralSpin.ι_mulVec_toConv_comp_vectorActionMap`: its description on points.
* `TauCeti.GeneralSpin.exists_toConv_comp_vectorActionMap_eq_iff`: a point of `O(q)` lifts to
  `GSpin(q)` exactly when it is conjugation by an element of the special Clifford group.
* `TauCeti.GeneralSpin.det_toConv_comp_vectorActionMap_eq_one`: `ρ(g)` has determinant one.
* `TauCeti.GeneralSpin.detKernelVectorAction`: the vector action as a morphism
  `GSpin(q) ⟶ ker(det)`.
* `TauCeti.GeneralSpin.mapDomain_detKernelVectorActionMap_eq_one_iff`: it has the same kernel on
  points as the vector action to `O(q)`.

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
    ← GeneralPin.pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap, vectorActionMap_def,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]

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

/-- **A point `x` of `O(q)` lifts to `GSpin(q)` exactly when it is conjugation by an element of the
special Clifford group** of `q_A`. -/
theorem exists_toConv_comp_vectorActionMap_eq_iff
    (x : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R n q)
      (CommAlgCat.of R A)) :
    (∃ g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A),
      toConv (g.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b)) = x) ↔
      ∃ u ∈ specialCliffordGroup (baseChangeForm q A), ∀ v : Fin n → A,
        ι (baseChangeForm q A) (((QuadraticOrthogonal.pointsMulEquiv R n q A x : GL (Fin n) A) :
          Matrix (Fin n) (Fin n) A) *ᵥ v) = u * ι (baseChangeForm q A) v * ↑u⁻¹ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (pointsMulEquiv b A g).property, ι_mulVec_toConv_comp_vectorActionMap b g⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨(pointsMulEquiv b A).symm ⟨u, hu⟩,
      (QuadraticOrthogonal.pointsMulEquiv R n q A).injective (Subtype.ext (Units.ext ?_))⟩
    refine Matrix.mulVec_injective (funext fun v ↦
      ι_injective_of_projective (baseChangeForm q A) ?_)
    rw [ι_mulVec_toConv_comp_vectorActionMap, h, MulEquiv.apply_symm_apply]

/-- **The vector action of `GSpin(q)` has determinant one**, for every quadratic form. -/
@[simp]
theorem det_toConv_comp_vectorActionMap_eq_one :
    ((QuadraticOrthogonal.pointsMulEquiv R n q A
      (toConv (p.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b))) :
          GL (Fin n) A) : Matrix (Fin n) (Fin n) A).det = 1 := by
  have h := det_cliffordGroupToOrthogonal_eq_one_of_mem_even
    (ι_injective_of_projective (baseChangeForm q A)) (algebraMap_injective_of_projective _)
    (x := Subgroup.inclusion (specialCliffordGroup_le_cliffordGroup _) (pointsMulEquiv b A p))
    (mem_specialCliffordGroup_iff.mp (pointsMulEquiv b A p).property).2
  rw [← pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap] at h
  rw [← Matrix.det_mulVecLin, ← h]
  refine congrArg LinearMap.det <| LinearMap.ext fun v ↦ ?_
  rw [Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap,
    QuadraticOrthogonal.pointsMulEquivOrthogonalGroup_apply]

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
    exact ⟨Subtype.property _, det_toConv_comp_vectorActionMap_eq_one b g⟩
  rw [GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    CommHopfAlgCat.quotientPointsHom_apply] at h
  simpa only [p, g, ofConv_toConv, AlgHom.id_comp, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_toAlgHom] using h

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
@[reassoc (attr := simp)]
theorem mkQuotient_comp_detKernelVectorActionMap :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.detKernelHopfIdeal R n q) ≫ detKernelVectorActionMap b =
      CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.definingHopfIdeal R n q) ≫ vectorActionMap b :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- In coordinates, the vector action to `ker(det)` followed by the inclusion `ker(det) ⊆ O(q)` is
the vector action to `O(q)`. -/
@[reassoc (attr := simp)]
theorem quotientMapOfLe_comp_detKernelVectorActionMap :
    CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R n q) ≫
      detKernelVectorActionMap b = vectorActionMap b :=
  CommHopfAlgCat.mkQuotient_hom_ext <| by
    rw [CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc,
      mkQuotient_comp_detKernelVectorActionMap]

/-- The vector actions to `ker(det)` and to `O(q)` have the same kernel on points. -/
theorem mapDomain_detKernelVectorActionMap_eq_one_iff {A : Type w} [CommRing A]
    [Algebra R A] (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (detKernelVectorActionMap b).hom y = 1 ↔
      BialgHom.mapDomain (vectorActionMap b).hom y = 1 :=
  (CommHopfAlgCat.mapDomain_eq_one_iff_of_mkQuotient_comp_eq
    (mkQuotient_comp_detKernelVectorActionMap b) y).trans
    (CommHopfAlgCat.mapDomain_eq_one_iff_of_mkQuotient_comp_eq rfl y).symm

/-- **The vector action to `ker(det)` followed by the inclusion into `GLₙ`** is the vector action
to `O(q)` followed by the inclusion into `GLₙ`. -/
@[reassoc (attr := simp)]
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
