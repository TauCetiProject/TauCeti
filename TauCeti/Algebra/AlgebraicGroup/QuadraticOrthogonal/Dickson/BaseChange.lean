/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SpecialOrthogonal
public import TauCeti.LinearAlgebra.QuadraticForm.EtaleNormalForm
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate

/-!
# Base change of the Dickson invariant and of the special orthogonal group scheme

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, which is split over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`), and let `R → S` be a morphism of commutative rings. The
base-change isomorphism `O(q)_S ≅ O(q_S)` (`TauCeti.QuadraticOrthogonal.groupSchemeBaseChangeIso`)
carries the Dickson invariant of `q` to that of `q_S`, so the formation of
```text
SO(q) = ker (D_q : O(q) → ℤ/2ℤ)
```
commutes with base change along every `R → S`. Nothing is assumed of `2`; the kernel of the
determinant on `O(q)` also commutes with base change, but it is not `SO(q)` where `2` is not
invertible.

As for `TauCeti.QuadraticOrthogonal.coordinateHopfAlgebraBaseChangeIso`, the results are stated for
any form `q'` over `S` with the coefficients of `q`, in particular for `q' = q_S`. Such a form is
flat-locally split (`QuadraticForm.IsFlatLocallySplit.of_coefficientMatrix_map`), so its Dickson
invariant is defined. For the split forms `q = q_{2n}` and `q' = q_{2n}`, the hypotheses are
`QuadraticForm.isFlatLocallySplit_splitForm` and
`TauCeti.QuadraticForm.coefficientMatrix_splitForm_map`, and
`TauCeti.QuadraticOrthogonal.dicksonMap_splitForm` identifies the Dickson invariants.

The two Dickson invariants are compared by the characterization
`TauCeti.QuadraticOrthogonal.eq_dicksonMap_of_forall_splitConj`: over an `S`-algebra `A` over which
`P` splits `q'`, the matrix `P` also splits `q`, a point of `O(q')` has the same matrix `g` as the
point of `O(q)` it restricts to, and both Dickson invariants are that of `P g P⁻¹`.

## Main definitions

* `TauCeti.QuadraticOrthogonal.dicksonKernelCoordinateHopfAlgebraBaseChangeIso` and
  `TauCeti.QuadraticOrthogonal.dicksonKernelGroupSchemeBaseChangeIso`: the base change of `SO(q)`
  is `SO(q')`.

## Main results

* `TauCeti.QuadraticOrthogonal.baseChangeMap_dicksonMap_comp_baseChangeIso_hom`:
  the base change of `D_q` is `D_{q'}`.
* `TauCeti.QuadraticOrthogonal.dicksonMap_delta_baseChangePointsMulEquiv`: a point of `O(q')` and
  the point of `O(q)` it restricts to have the same Dickson invariant.
* `TauCeti.QuadraticOrthogonal.map_dicksonKernelInclusion_comp_groupSchemeBaseChangeIso_hom`: the
  base-change isomorphisms of `SO(q)` and `O(q)` are compatible with the inclusions.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the Dickson invariant and
  the special orthogonal group scheme of a nondegenerate quadratic space of even rank.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsFlatLocallySplit IsSplitting coefficientMatrix)
open TauCeti.QuadraticForm (splitForm coefficientMatrix_splitForm_map)
open scoped TensorProduct

namespace TauCeti.QuadraticOrthogonal

universe u v w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

section Coordinate

variable {R : Type u} {S : Type max u v} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} [NeZero n]
  {q : QuadraticForm R (Fin (2 * n) → R)} {q' : QuadraticForm S (Fin (2 * n) → S)}

/-- **Base change of the Dickson invariant.** If the coefficients of `q` map to those of `q'` along
`R → S`, the base-change isomorphisms of `O(q)` and of the constant group `ℤ/2ℤ` carry the scalar
extension of `D_q` to `D_{q'}`. -/
@[reassoc]
theorem baseChangeMap_dicksonMap_comp_baseChangeIso_hom
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    CommHopfAlgCat.baseChangeMap (K := S) (dicksonMap hq) ≫
        (coordinateHopfAlgebraBaseChangeIso h).hom =
      (_root_.CommHopfAlgCat.isoMk (ConstantGroup.baseChangeCoordinateBialgEquiv R S
          (Multiplicative (ZMod 2)))).hom ≫ dicksonMap (hq.of_coefficientMatrix_map h) := by
  rw [← Iso.inv_comp_eq]
  refine eq_dicksonMap_of_forall_splitConj (hq.of_coefficientMatrix_map h) _ fun A _ _ P hP p ↦
    ConstantGroup.zmodTwo_point_ext S ?_
  let _ : Algebra R A := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  obtain rfl := QuadraticForm.eq_baseChangeForm_of_coefficientMatrix_map h
  have hP' : IsSplitting q P := QuadraticForm.isSplitting_baseChangeForm_iff.mp hP
  -- `p₀` is the point of `O(q)` to which `p` restricts.
  let p₀ := CommHopfAlgCat.baseChangePointsMulEquiv (K := S) (CommAlgCat.of S A)
    (coordinateHopfAlgebra R (2 * n) q) ((CommHopfAlgCat.Hom.mapPointsFunctor
      (coordinateHopfAlgebraBaseChangeIso h).hom).app (CommAlgCat.of S A) p)
  have hp₀ : p.ofConv ((coordinateHopfAlgebraBaseChangeIso h).hom.hom
      (1 ⊗ₜ[R] (dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ))) =
        splitEvenDickson (splitPointsMulEquiv R n A (splitConj hP' p₀)) := by
    rw [← dicksonMap_delta_eq_splitEvenDickson hq hP']
    exact ((CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply _ _ _ _).trans
      (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ _ _)).symm
  have hsplit : splitPointsMulEquiv R n A (splitConj hP' p₀) =
      splitPointsMulEquiv S n A (splitConj hP p) := by
    refine .trans (congrArg (splitPointsMulEquiv R n A) ?_)
      (splitPointsMulEquiv_baseChangePointsMulEquiv R S n (CommAlgCat.of S A) (splitConj hP p))
    refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective (Subtype.ext ?_)
    rw [coe_pointsMulEquiv_splitConj]
    refine .trans ?_ ((coe_pointsMulEquiv_baseChangePointsMulEquiv
      (coefficientMatrix_splitForm_map R (2 * n) S) (CommAlgCat.of S A) (splitConj hP p)).trans
        (coe_pointsMulEquiv_splitConj hP p)).symm
    exact congrArg (P * · * P⁻¹)
      (coe_pointsMulEquiv_baseChangePointsMulEquiv h (CommAlgCat.of S A) p)
  have hδ : (ConstantGroup.baseChangeCoordinateBialgEquiv R S (Multiplicative (ZMod 2))).symm
      (ConstantGroup.delta S (Multiplicative (ZMod 2)) τ) =
        1 ⊗ₜ[R] ConstantGroup.delta R (Multiplicative (ZMod 2)) τ := by
    rw [← ConstantGroup.baseChangeCoordinateBialgEquiv_one_tmul_delta R S,
      BialgEquiv.symm_apply_apply]
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, splitDicksonMap_delta,
    ← hsplit, ← hp₀, _root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply]
  refine congrArg (fun x ↦ p.ofConv ((coordinateHopfAlgebraBaseChangeIso h).hom.hom
    ((CommHopfAlgCat.baseChangeMap (K := S) (dicksonMap hq)).hom x)))
    hδ |>.trans ?_
  rw [CommHopfAlgCat.baseChangeMap_apply_tmul]

/-- **The Dickson invariant of a point is unchanged by base change of the coefficient ring**: a
point of `O(q')` over `S` and the point of `O(q)` over `R` it restricts to have the same Dickson
invariant. -/
theorem dicksonMap_delta_baseChangePointsMulEquiv
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n))))
    (A : CommAlgCat.{w} S)
    (p : HopfAlgebra.points (R := S) (H := coordinateHopfAlgebra S (2 * n) q') A) :
    (CommHopfAlgCat.baseChangePointsMulEquiv (K := S) A (coordinateHopfAlgebra R (2 * n) q)
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (coordinateHopfAlgebraBaseChangeIso h).hom).app A p)).ofConv
        ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      p.ofConv ((dicksonMap (hq.of_coefficientMatrix_map h)).hom
        (ConstantGroup.delta S (Multiplicative (ZMod 2)) τ)) := by
  refine ((CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply _ _ _ _).trans
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ _ _)).trans (congrArg p.ofConv ?_)
  have hd := DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom
    (baseChangeMap_dicksonMap_comp_baseChangeIso_hom hq h))
    (1 ⊗ₜ[R] ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)
  rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply,
    CommHopfAlgCat.baseChangeMap_apply_tmul] at hd
  exact hd.trans (congrArg (dicksonMap (hq.of_coefficientMatrix_map h)).hom
    (ConstantGroup.baseChangeCoordinateBialgEquiv_one_tmul_delta R S _ _))

/-- **Base change of the Hopf ideal of `SO(q)`**: the base-change isomorphism of `O(q)` carries the
base change of the Hopf ideal of `SO(q)` onto the Hopf ideal of `SO(q')`. -/
theorem map_baseChangeHopfIdeal_dicksonKernelHopfIdeal
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := S) (dicksonKernelHopfIdeal hq)).map
        (coordinateHopfAlgebraBaseChangeIso h).hom.hom =
      dicksonKernelHopfIdeal (hq.of_coefficientMatrix_map h) := by
  rw [dicksonKernelHopfIdeal, dicksonKernelHopfIdeal,
    CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal, ← CommHopfAlgCat.kernelHopfIdeal_comp,
    baseChangeMap_dicksonMap_comp_baseChangeIso_hom hq h,
    CommHopfAlgCat.kernelHopfIdeal_comp_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2]

/-- **Base change of the coordinate Hopf algebra of `SO(q)`**: its scalar extension along `R → S`
is the coordinate Hopf algebra of `SO(q')`. -/
noncomputable def dicksonKernelCoordinateHopfAlgebraBaseChangeIso
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    CommHopfAlgCat.baseChange (K := S) (dicksonKernelCoordinateHopfAlgebra hq) ≅
      dicksonKernelCoordinateHopfAlgebra (hq.of_coefficientMatrix_map h) :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq _ _ (coordinateHopfAlgebraBaseChangeIso h)
    (map_baseChangeHopfIdeal_dicksonKernelHopfIdeal hq h)

/-- The base-change isomorphism of the coordinate Hopf algebra of `SO(q)` is compatible with the
quotient morphisms from the coordinate Hopf algebras of `O(q)` and `O(q')`. -/
@[simp]
theorem baseChangeMap_mkQuotient_comp_dicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    CommHopfAlgCat.baseChangeMap (K := S)
        (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R (2 * n) q)
          (dicksonKernelHopfIdeal hq)) ≫
        (dicksonKernelCoordinateHopfAlgebraBaseChangeIso hq h).hom =
      (coordinateHopfAlgebraBaseChangeIso h).hom ≫
        CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra S (2 * n) q')
          (dicksonKernelHopfIdeal (hq.of_coefficientMatrix_map h)) :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _
    (map_baseChangeHopfIdeal_dicksonKernelHopfIdeal hq h)

/-- The inverse base-change isomorphism of the coordinate Hopf algebra of `SO(q)` is compatible with
the quotient morphisms from the coordinate Hopf algebras of `O(q)` and `O(q')`. -/
@[reassoc]
theorem mkQuotient_comp_dicksonKernelCoordinateHopfAlgebraBaseChangeIso_inv
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra S (2 * n) q')
          (dicksonKernelHopfIdeal (hq.of_coefficientMatrix_map h)) ≫
        (dicksonKernelCoordinateHopfAlgebraBaseChangeIso hq h).inv =
      (coordinateHopfAlgebraBaseChangeIso h).inv ≫
        CommHopfAlgCat.baseChangeMap (K := S)
          (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R (2 * n) q)
            (dicksonKernelHopfIdeal hq)) :=
  CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIsoOfMapEq_inv _ _ _
    (map_baseChangeHopfIdeal_dicksonKernelHopfIdeal hq h)

end Coordinate

section GroupScheme

/- The coordinate results above are stated for `S : Type (max u v)`. Below `S : Type u`, and they
are applied with `v = u` written out (`.{u, u}`): left implicit, the level constraint
`max u ?v = u` makes elaboration compare the coordinate isomorphisms by unfolding them. -/

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} [NeZero n]
  {q : QuadraticForm R (Fin (2 * n) → R)} {q' : QuadraticForm S (Fin (2 * n) → S)}

/-- **Base change of `SO(q)`**: if the coefficients of `q` map to those of `q'` along `R → S`, the
base change of `SO(q)` to `S` is `SO(q')`. The form `q'` is flat-locally split by
`QuadraticForm.IsFlatLocallySplit.of_coefficientMatrix_map`. -/
noncomputable def dicksonKernelGroupSchemeBaseChangeIso
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    (Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapGrp.obj
        (dicksonKernelGroupScheme hq) ≅
      dicksonKernelGroupScheme (hq.of_coefficientMatrix_map h) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := S)
      (dicksonKernelCoordinateHopfAlgebra hq) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of S)).mapIso
      (dicksonKernelCoordinateHopfAlgebraBaseChangeIso.{u, u} hq h).symm.op

/-- The base-change isomorphism of `SO(q)` is the comparison of Hopf spectra followed by the
spectrum of the inverse base-change isomorphism of coordinate Hopf algebras. -/
theorem dicksonKernelGroupSchemeBaseChangeIso_def
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    dicksonKernelGroupSchemeBaseChangeIso hq h =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := S)
          (dicksonKernelCoordinateHopfAlgebra hq) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of S)).mapIso
          (dicksonKernelCoordinateHopfAlgebraBaseChangeIso.{u, u} hq h).symm.op :=
  (rfl)

/-- **Base change of `SO(q)` is compatible with the inclusions.** Along the base-change isomorphisms
of `SO(q)` and `O(q)`, the base change of the inclusion of `SO(q)` into `O(q)` is the inclusion of
`SO(q')` into `O(q')`. -/
@[reassoc]
theorem map_dicksonKernelInclusion_comp_groupSchemeBaseChangeIso_hom
    (hq : IsFlatLocallySplit q)
    (h : (coefficientMatrix q (Pi.basisFun R (Fin (2 * n)))).map (algebraMap R S) =
      coefficientMatrix q' (Pi.basisFun S (Fin (2 * n)))) :
    (Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapGrp.map
          (dicksonKernelInclusion hq) ≫ (groupSchemeBaseChangeIso h).hom =
      (dicksonKernelGroupSchemeBaseChangeIso hq h).hom ≫
        dicksonKernelInclusion (hq.of_coefficientMatrix_map h) := by
  rw [dicksonKernelInclusion_def, dicksonKernelInclusion_def, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, groupSchemeBaseChangeIso_def,
    GeneralLinear.hopfIdealBaseChangeIso_def, dicksonKernelGroupSchemeBaseChangeIso_def]
  exact AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _
    (baseChangeMap_mkQuotient_comp_dicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom.{u, u}
      hq h)

end GroupScheme

end TauCeti.QuadraticOrthogonal
