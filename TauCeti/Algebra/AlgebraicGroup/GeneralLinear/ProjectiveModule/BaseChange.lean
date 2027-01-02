/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ProjectiveModule.Basic
public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv

/-!
# Base change of the general linear group scheme of a finite projective module

Let `V` be a finite projective module over a commutative ring `R`, and `K` a commutative
`R`-algebra. The base change along `R → K` of the general linear group scheme `GL(V)`
(`TauCeti.GeneralLinear.ProjectiveModule.groupScheme`) is `GL(K ⊗[R] V)`: over a `K`-algebra `A`,
the points of both are the automorphisms of `A ⊗[K] (K ⊗[R] V)`, which is canonically `A ⊗[R] V`.

## Main declarations

* `TauCeti.GeneralLinear.ProjectiveModule.baseChangePointsMulEquiv`: the points of the base change
  of `GL(V)`, as automorphisms of `A ⊗[K] (K ⊗[R] V)`.
* `TauCeti.GeneralLinear.ProjectiveModule.baseChangeIso`: the comparison of coordinate Hopf
  algebras, which preserves these automorphisms.
* `TauCeti.GeneralLinear.ProjectiveModule.groupSchemeBaseChangeIso`: the comparison of group
  schemes.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.GeneralLinear.ProjectiveModule

universe u v w t

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Projective R V] [Module.Finite R V]

section BaseChange

section Points

variable {K : Type t} [CommRing K] [Algebra R K]

variable (R V K) in
/-- **The points of the base change of `GL(V)`** along `R → K`, over a `K`-algebra `A`: the points
of `GL(V)` over `A`, read as automorphisms of `A ⊗[K] (K ⊗[R] V)` through the canonical equivalence
with `A ⊗[R] V`. -/
noncomputable def baseChangePointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] :
    HopfAlgebra.points (R := K)
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A) ≃*
      ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) :=
  (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := coordinateHopfAlgebra R V)
      (R := A)).symm.trans <|
    (pointsMulEquiv R V A).trans
      (LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm)

variable {A : Type w} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

/-- The automorphism attached to a point of the base change of `GL(V)` is that of its restriction
to `GL(V)`, conjugated by the canonical equivalence. -/
theorem baseChangePointsMulEquiv_apply
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    baseChangePointsMulEquiv R V K A p =
      LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm
        (pointsMulEquiv R V A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
          (A := coordinateHopfAlgebra R V) (R := A)).symm p)) :=
  (rfl)

/-- **The points of the base change of `GL(V)` are natural in the value algebra.** -/
theorem baseChangePointsMulEquiv_mapValue_rTensor {B : Type*} [CommRing B] [Algebra R B]
    [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A))
    (x : A ⊗[K] (K ⊗[R] V)) :
    baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ p)
        (φ.toLinearMap.rTensor (K ⊗[R] V) x) =
      φ.toLinearMap.rTensor (K ⊗[R] V) (baseChangePointsMulEquiv R V K A p x) := by
  rw [baseChangePointsMulEquiv_apply, baseChangePointsMulEquiv_apply,
    AlgHom.baseChangePointsMulEquiv_symm_mapValue]
  refine LinearEquiv.autCongr_cancelBaseChange_symm_apply_rTensor (fun y ↦ ?_) x
  rw [← AlgHom.toLinearMap_restrictScalars]
  exact pointsMulEquiv_mapValue_rTensor (φ.restrictScalars R) _ y

/-- Points of `GL(K ⊗[R] V)` and of the base change of `GL(V)` with the same automorphism still have
the same automorphism after changing the value algebra. -/
private theorem baseChangePointsMulEquiv_mapValue_congr {B : Type*} [CommRing B] [Algebra R B]
    [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V)) (CommAlgCat.of K A))
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A))
    (h : pointsMulEquiv K (K ⊗[R] V) A x = baseChangePointsMulEquiv R V K A y) :
    pointsMulEquiv K (K ⊗[R] V) B
        (AlgHom.mapValue (H := coordinateHopfAlgebra K (K ⊗[R] V)) φ x) =
      baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ y) := by
  refine LinearEquiv.eq_of_forall_apply_rTensor (pointsMulEquiv_mapValue_rTensor φ x) ?_
  rw [h]
  exact baseChangePointsMulEquiv_mapValue_rTensor φ y

end Points

variable (R V) (K : Type max u t) [CommRing K] [Algebra R K]

/-- **Base change of `GL(V)`**: the scalar extension along `R → K` of the coordinate Hopf algebra of
`GL(V)` is that of `GL(K ⊗[R] V)`. The isomorphism matches the points with the same action on
`A ⊗[K] (K ⊗[R] V)` (`baseChangePointsMulEquiv_comp_baseChangeIso_hom`). -/
noncomputable def baseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) ≅
      coordinateHopfAlgebra K (K ⊗[R] V) :=
  CommHopfAlgCat.isoOfPointsTower (S := R)
    (fun A [CommRing A] [Algebra K A] ↦ (A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V)))
    (fun A ↦ pointsMulEquiv K (K ⊗[R] V) A) (fun A ↦ baseChangePointsMulEquiv R V K A)
    baseChangePointsMulEquiv_mapValue_congr

/-- **The base-change isomorphism preserves the action on `A ⊗[K] (K ⊗[R] V)`**: a point of
`GL(K ⊗[R] V)` and the point of the base change of `GL(V)` that it induces are the same
automorphism. -/
@[simp]
theorem baseChangePointsMulEquiv_comp_baseChangeIso_hom (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V))
      (CommAlgCat.of K A)) :
    baseChangePointsMulEquiv R V K A (toConv (p.ofConv.comp ((baseChangeIso R V K).hom.hom :
        CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) →ₐ[K]
          coordinateHopfAlgebra K (K ⊗[R] V)))) =
      pointsMulEquiv K (K ⊗[R] V) A p := by
  unfold baseChangeIso
  exact CommHopfAlgCat.apply_comp_isoOfPointsTower_hom _ _ _
    baseChangePointsMulEquiv_mapValue_congr (pointsMulEquiv K (K ⊗[R] V) A)
    (baseChangePointsMulEquiv R V K A)
    (fun _ ↦ baseChangePointsMulEquiv_mapValue_congr) p

/-- **The point of `GL(K ⊗[R] V)` induced by a point of the base change of `GL(V)`** has the same
action on `A ⊗[K] (K ⊗[R] V)`. -/
@[simp]
theorem pointsMulEquiv_comp_baseChangeIso_inv (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (x : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    pointsMulEquiv K (K ⊗[R] V) A (toConv (x.ofConv.comp ((baseChangeIso R V K).inv.hom :
        coordinateHopfAlgebra K (K ⊗[R] V) →ₐ[K]
          CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)))) =
      baseChangePointsMulEquiv R V K A x :=
  (baseChangePointsMulEquiv_comp_baseChangeIso_hom R V K A _).symm.trans
    (congrArg _ (CommHopfAlgCat.toConv_comp_inv_comp_hom (baseChangeIso R V K) x))

end BaseChange

section GroupSchemeBaseChange

variable (R V) (K : Type u) [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `GL(V)`** along `R → K` is `GL(K ⊗[R] V)`. -/
noncomputable def groupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj (groupScheme R V) ≅
      groupScheme K (K ⊗[R] V) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso (baseChangeIso.{u, v, u} R V K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem groupSchemeBaseChangeIso_def :
    groupSchemeBaseChangeIso R V K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (baseChangeIso.{u, v, u} R V K).symm.op :=
  (rfl)

end GroupSchemeBaseChange

end TauCeti.GeneralLinear.ProjectiveModule
