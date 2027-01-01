/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ProjectiveModule.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.BaseChange
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate

/-!
# Base change of the orthogonal group scheme of a finite projective module

Let `q` be a quadratic form on a finite projective module `V` over a commutative ring `R`, and `K` a
commutative `R`-algebra. The base change along `R → K` of the orthogonal group scheme `O(q)`
(`TauCeti.QuadraticOrthogonal.ProjectiveModule.groupScheme`) is `O(q_K)`, for `q_K` the extension of
`q` to `K ⊗[R] V`, compatibly with the inclusions into the general linear group schemes.

## Main declarations

* `TauCeti.QuadraticOrthogonal.ProjectiveModule.baseChangeIso`: the comparison of coordinate Hopf
  algebras, and its effect on points (`pointsMulEquiv_comp_baseChangeIso_hom`).
* `TauCeti.QuadraticOrthogonal.ProjectiveModule.groupSchemeBaseChangeIso`: the comparison of group
  schemes, compatible with the inclusions (`map_inclusion_comp_groupSchemeBaseChangeIso_hom`).

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.1.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.QuadraticOrthogonal.ProjectiveModule

universe u v w t

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Projective R V] [Module.Finite R V] (q : QuadraticForm R V)

section BaseChange

variable (K : Type max u t) [CommRing K] [Algebra R K]

/-- **The Hopf ideal of `O(q)` is compatible with base change**: the base change of `GL(V)` along
`R → K` carries the extension of the ideal of `O(q)` to the ideal of `O(q_K)`. -/
theorem map_baseChangeHopfIdeal_definingHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal q)).map
        (GeneralLinear.ProjectiveModule.baseChangeIso.{u, v, t} R V K).hom.hom =
      definingHopfIdeal (q.scalarExtension K) :=
  CommHopfAlgCat.map_baseChangeHopfIdeal_eq_of_forall_mem_iff.{u, u, max u t} _ _
    fun A _ _ _ _ p ↦ by
    rw [mem_quotientPointsSubgroup_definingHopfIdeal_iff,
      mem_quotientPointsSubgroup_definingHopfIdeal_iff,
      ← GeneralLinear.ProjectiveModule.baseChangePointsMulEquiv_comp_baseChangeIso_hom R V K A p,
      GeneralLinear.ProjectiveModule.baseChangePointsMulEquiv_apply,
      ← QuadraticForm.cancelScalarExtension_symm_toLinearEquiv K A q,
      QuadraticMap.IsometryEquiv.autCongr_mem_orthogonalGroup_iff]

/-- **Base change of `O(q)`**: the scalar extension along `R → K` of the coordinate Hopf algebra of
`O(q)` is that of `O(q_K)`, for `q_K` the extension of `q` to `K ⊗[R] V`. -/
noncomputable def baseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q) ≅
      coordinateHopfAlgebra (q.scalarExtension K) :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq (definingHopfIdeal q)
    (definingHopfIdeal (q.scalarExtension K))
    (GeneralLinear.ProjectiveModule.baseChangeIso.{u, v, t} R V K)
    (map_baseChangeHopfIdeal_definingHopfIdeal.{u, v, t} q K)

/-- Base change of `O(q)` is compatible with the coordinate morphisms of the inclusions into the
general linear groups. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_baseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q)) ≫
        (baseChangeIso.{u, v, t} q K).hom =
      (GeneralLinear.ProjectiveModule.baseChangeIso.{u, v, t} R V K).hom ≫
        CommHopfAlgCat.mkQuotient _ (definingHopfIdeal (q.scalarExtension K)) :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _ _

/-- **The base-change isomorphism on points**: a point of `O(q_K)` over a `K`-algebra `A` and the
point of `O(q)` over `A` that it induces are the same orthogonal automorphism, through the canonical
isometry between the extension of `q_K` to `A` and `q_A`. -/
@[simp]
theorem pointsMulEquiv_comp_baseChangeIso_hom (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra (q.scalarExtension K))
      (CommAlgCat.of K A)) :
    pointsMulEquiv q A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra q) (R := A)).symm
        (toConv (p.ofConv.comp ((baseChangeIso.{u, v, t} q K).hom.hom :
          CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q) →ₐ[K]
            coordinateHopfAlgebra (q.scalarExtension K))))) =
      (QuadraticForm.cancelScalarExtension K A q).orthogonalGroupCongr
        (pointsMulEquiv (q.scalarExtension K) A p) := by
  refine Subtype.ext ?_
  rw [QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr, coe_pointsMulEquiv, coe_pointsMulEquiv,
    baseChangeIso, CommHopfAlgCat.quotientPointsHom_comp_quotientBaseChangeIsoOfMapEq_hom,
    ← GeneralLinear.ProjectiveModule.baseChangePointsMulEquiv_comp_baseChangeIso_hom R V K A,
    GeneralLinear.ProjectiveModule.baseChangePointsMulEquiv_apply,
    QuadraticForm.cancelScalarExtension_toLinearEquiv, ← LinearEquiv.autCongr_symm,
    MulEquiv.apply_symm_apply]

/-- **The inverse of the base-change isomorphism on points**: a point of the base change of `O(q)`
over a `K`-algebra `A` induces the point of `O(q_K)` with the same orthogonal automorphism, through
the canonical isometry between the extension of `q_K` to `A` and `q_A`. -/
@[simp]
theorem orthogonalGroupCongr_pointsMulEquiv_comp_baseChangeIso_inv (A : Type w) [CommRing A]
    [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (x : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q)) (CommAlgCat.of K A)) :
    (QuadraticForm.cancelScalarExtension K A q).orthogonalGroupCongr
        (pointsMulEquiv (q.scalarExtension K) A
          (toConv (x.ofConv.comp ((baseChangeIso.{u, v, t} q K).inv.hom :
            coordinateHopfAlgebra (q.scalarExtension K) →ₐ[K]
              CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q))))) =
      pointsMulEquiv q A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra q) (R := A)).symm x) :=
  (pointsMulEquiv_comp_baseChangeIso_hom q K A _).symm.trans <|
    congrArg (fun y ↦ pointsMulEquiv q A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
      (A := coordinateHopfAlgebra q) (R := A)).symm y))
      (CommHopfAlgCat.toConv_comp_inv_comp_hom (baseChangeIso.{u, v, t} q K) x)

end BaseChange

section GroupSchemeBaseChange

variable (K : Type u) [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `O(q)`** along `R → K` is `O(q_K)`. -/
noncomputable def groupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj (groupScheme q) ≅
      groupScheme (q.scalarExtension K) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra q) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso (baseChangeIso.{u, v, u} q K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem groupSchemeBaseChangeIso_def :
    groupSchemeBaseChangeIso q K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra q) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (baseChangeIso.{u, v, u} q K).symm.op :=
  (rfl)

/-- **Base change of `O(q)` is compatible with the inclusions**: the base change of the inclusion of
`O(q)` into `GL(V)` is the inclusion of `O(q_K)` into `GL(K ⊗[R] V)`. -/
@[reassoc]
theorem map_inclusion_comp_groupSchemeBaseChangeIso_hom :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.map (inclusion q) ≫
        (GeneralLinear.ProjectiveModule.groupSchemeBaseChangeIso R V K).hom =
      (groupSchemeBaseChangeIso q K).hom ≫ inclusion (q.scalarExtension K) := by
  rw [inclusion_def, inclusion_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, GeneralLinear.ProjectiveModule.groupSchemeBaseChangeIso_def,
    groupSchemeBaseChangeIso_def]
  exact AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _
    (baseChangeMap_mkQuotient_comp_baseChangeIso_hom.{u, v, u} q K)

end GroupSchemeBaseChange

end TauCeti.QuadraticOrthogonal.ProjectiveModule
