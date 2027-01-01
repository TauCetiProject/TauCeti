/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.ProjectiveModule.SpecialOrthogonal.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.BaseChange
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate

/-!
# Base change of the special orthogonal group scheme of a form on a finite free module

Let `q` be a nondegenerate quadratic form on a finite free module `V` over a commutative ring `R`,
and let `q_K` be its extension to `K ⊗[R] V` along a ring homomorphism `R → K`. The base-change
isomorphism `O(q)_K ≅ O(q_K)`
(`TauCeti.QuadraticOrthogonal.ProjectiveModule.groupSchemeBaseChangeIso`) restricts to an
isomorphism `SO(q)_K ≅ SO(q_K)`. Nothing is assumed of `2`, of `K` or of the rank of `V`.

## Main definitions

* `TauCeti.QuadraticOrthogonal.ProjectiveModule.specialBaseChangeIso` and
  `TauCeti.QuadraticOrthogonal.ProjectiveModule.specialGroupSchemeBaseChangeIso`: the base change of
  `SO(q)` along `R → K` is `SO(q_K)`.

## Main results

* `TauCeti.QuadraticOrthogonal.ProjectiveModule.map_baseChangeHopfIdeal_specialHopfIdeal`: the
  base-change isomorphism of `O(q)` carries the Hopf ideal of `SO(q)` to that of `SO(q_K)`.
* `coe_specialPointsMulEquiv_comp_specialBaseChangeIso_hom`, in the namespace
  `TauCeti.QuadraticOrthogonal.ProjectiveModule`: on points, the base-change isomorphism is
  conjugation by the canonical isometry between the extension of `q_K` to `A` and `q_A`.
* `map_specialInclusion_comp_groupSchemeBaseChangeIso_hom`, in the same namespace: the base-change
  isomorphisms of `SO(q)` and `O(q)` are compatible with the inclusions.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the special orthogonal group
  scheme of a nondegenerate quadratic space.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.QuadraticOrthogonal.ProjectiveModule

universe u v w t

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] {q : QuadraticForm R V} (hq : q.IsDiscrNondegenerate)

section Coordinate

variable (K : Type max u t) [CommRing K] [Algebra R K]

/-- **The points of `SO(q)` are unchanged by base change of the coefficient ring**: a point of
`O(q_K)` with values in a `K`-algebra lies in `SO(q_K)` exactly when the point of `O(q)` it
restricts to lies in `SO(q)`. -/
theorem baseChangePointsMulEquiv_symm_mem_quotientPointsSubgroup_specialHopfIdeal_iff
    {A : Type w} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra (q.scalarExtension K))
      (CommAlgCat.of K A)) :
    (AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra q) (R := A)).symm
        (toConv (p.ofConv.comp ((baseChangeIso.{u, v, t} q K).hom.hom :
          CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra q) →ₐ[K]
            coordinateHopfAlgebra (q.scalarExtension K)))) ∈
        CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A) ↔
      p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal (hq.scalarExtension K))
        (CommAlgCat.of K A) := by
  cases subsingleton_or_nontrivial K
  · -- over the trivial ring every point is trivial
    have : Subsingleton A := Module.subsingleton K A
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    exact iff_of_true (fun _ _ ↦ Subsingleton.elim (α := A) _ _)
      fun _ _ ↦ Subsingleton.elim (α := A) _ _
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have hr : Module.finrank K (K ⊗[R] V) = Module.finrank R V := Module.finrank_baseChange
  obtain ⟨n, _, hn⟩ | h := exists_finrank_eq_two_mul_or_not R V
  · rw [mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero hq _ hn,
      mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero _ p (hr.trans hn),
      dicksonMap_delta_baseChangePointsMulEquiv_symm hq hn K (hr.trans hn) p]
  · rw [specialHopfIdeal_eq_detKernelHopfIdeal hq h,
      specialHopfIdeal_eq_detKernelHopfIdeal (hq.scalarExtension K) (hr ▸ h)]
    exact (mem_quotientPointsSubgroup_detKernelHopfIdeal_iff_of_orthogonalGroupCongr_eq
      (QuadraticForm.cancelScalarExtension K A q)
      (pointsMulEquiv_comp_baseChangeIso_hom q K A p).symm).symm

/-- **The Hopf ideal of `SO(q)` is compatible with base change**: the base-change isomorphism of
`O(q)` along `R → K` carries the extension of the ideal of `SO(q)` to the ideal of `SO(q_K)`. -/
theorem map_baseChangeHopfIdeal_specialHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (specialHopfIdeal hq)).map
        (baseChangeIso.{u, v, t} q K).hom.hom =
      specialHopfIdeal (hq.scalarExtension K) :=
  CommHopfAlgCat.map_baseChangeHopfIdeal_eq_of_forall_mem_iff.{u, u, max u t} _ _
    fun _ _ _ _ _ p ↦
      baseChangePointsMulEquiv_symm_mem_quotientPointsSubgroup_specialHopfIdeal_iff hq K p

/-- **Base change of `SO(q)`**: the scalar extension along `R → K` of the coordinate Hopf algebra of
`SO(q)` is that of `SO(q_K)`, for `q_K` the extension of `q` to `K ⊗[R] V`. -/
noncomputable def specialBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (specialCoordinateHopfAlgebra hq) ≅
      specialCoordinateHopfAlgebra (hq.scalarExtension K) :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq (specialHopfIdeal hq)
    (specialHopfIdeal (hq.scalarExtension K)) (baseChangeIso.{u, v, t} q K)
    (map_baseChangeHopfIdeal_specialHopfIdeal.{u, v, t} hq K)

/-- Base change of `SO(q)` is compatible with the coordinate morphisms of the inclusions into the
orthogonal groups. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_specialBaseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient _ (specialHopfIdeal hq)) ≫
        (specialBaseChangeIso.{u, v, t} hq K).hom =
      (baseChangeIso.{u, v, t} q K).hom ≫
        CommHopfAlgCat.mkQuotient _ (specialHopfIdeal (hq.scalarExtension K)) :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _ _

/-- **The base-change isomorphism of `SO(q)` on points**: a point of `SO(q_K)` over a `K`-algebra
`A` and the point of `SO(q)` over `A` that it induces are the same orthogonal automorphism, through
the canonical isometry between the extension of `q_K` to `A` and `q_A`. -/
@[simp]
theorem coe_specialPointsMulEquiv_comp_specialBaseChangeIso_hom (A : Type w) [CommRing A]
    [Algebra R A] [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K)
      (H := specialCoordinateHopfAlgebra (hq.scalarExtension K)) (CommAlgCat.of K A)) :
    (specialPointsMulEquiv hq A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := specialCoordinateHopfAlgebra hq) (R := A)).symm
        (toConv (p.ofConv.comp ((specialBaseChangeIso.{u, v, t} hq K).hom.hom :
          CommHopfAlgCat.baseChange (K := K) (specialCoordinateHopfAlgebra hq) →ₐ[K]
            specialCoordinateHopfAlgebra (hq.scalarExtension K))))) :
        QuadraticMap.orthogonalGroup (q.scalarExtension A)) =
      (QuadraticForm.cancelScalarExtension K A q).orthogonalGroupCongr
        (specialPointsMulEquiv (hq.scalarExtension K) A p) := by
  rw [coe_specialPointsMulEquiv, coe_specialPointsMulEquiv, specialBaseChangeIso,
    CommHopfAlgCat.quotientPointsHom_comp_quotientBaseChangeIsoOfMapEq_hom,
    pointsMulEquiv_comp_baseChangeIso_hom]

end Coordinate

section GroupScheme

variable (K : Type u) [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `SO(q)`** along `R → K` is `SO(q_K)`. -/
noncomputable def specialGroupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj (specialGroupScheme hq) ≅
      specialGroupScheme (hq.scalarExtension K) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (specialCoordinateHopfAlgebra hq) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
      (specialBaseChangeIso.{u, v, u} hq K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem specialGroupSchemeBaseChangeIso_def :
    specialGroupSchemeBaseChangeIso hq K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (specialCoordinateHopfAlgebra hq) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (specialBaseChangeIso.{u, v, u} hq K).symm.op :=
  (rfl)

/-- **Base change of `SO(q)` is compatible with the inclusions**: the base change of the inclusion
of `SO(q)` into `O(q)` is the inclusion of `SO(q_K)` into `O(q_K)`. -/
@[reassoc]
theorem map_specialInclusion_comp_groupSchemeBaseChangeIso_hom :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.map (specialInclusion hq) ≫
        (groupSchemeBaseChangeIso q K).hom =
      (specialGroupSchemeBaseChangeIso hq K).hom ≫ specialInclusion (hq.scalarExtension K) := by
  rw [specialInclusion_def, specialInclusion_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, groupSchemeBaseChangeIso_def,
    specialGroupSchemeBaseChangeIso_def]
  exact AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _
    (baseChangeMap_mkQuotient_comp_specialBaseChangeIso_hom.{u, v, u} hq K)

end GroupScheme

end TauCeti.QuadraticOrthogonal.ProjectiveModule
