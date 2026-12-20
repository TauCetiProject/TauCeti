/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# The special orthogonal group scheme of the split form of even rank

Let `R` be a commutative ring, `n ≥ 1`, and `q_{2n}` the standard split form on `R^{2n}`
(`TauCeti.QuadraticForm.splitForm`). The special orthogonal group scheme of a nondegenerate
quadratic form of even rank `2n ≥ 2` is the kernel of its Dickson invariant. This file constructs
```text
SO(q_{2n}) = ker (D_q : O(q_{2n}) → ℤ/2ℤ)
```
as the kernel closed subgroup scheme (`TauCeti.CommHopfAlgCat.kernelSpec`) of the Dickson invariant
`TauCeti.QuadraticOrthogonal.splitDicksonMap`, a closed subgroup scheme of `O(q_{2n})`. Its points
with values in an `R`-algebra `A` are the orthogonal automorphisms of the split even space over `A`
with Dickson invariant `0` (`TauCeti.splitEvenDicksonKernel`), and its formation commutes with
base change along every `R → S`. Nothing is assumed of `2`.

Since `det = 1 - 2 D_q`, the points of `SO(q_{2n})` have determinant `1`
(`TauCeti.splitEvenDicksonKernel_le_specialOrthogonalGroup_subgroupOf`), and when multiplication by
`2` is injective they are exactly the points of determinant `1`
(`TauCeti.splitEvenDicksonKernel_eq_specialOrthogonalGroup_subgroupOf`). In characteristic two
`det` is trivial on `O(q_{2n})` but `D_q` is not: over `𝔽₂` the swap of the coordinates preserves
`q₂ = xy` and has determinant `1` and Dickson invariant `1`.

The base change is computed on points. A Hopf ideal is determined by the points it cuts out
(`TauCeti.HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq`), and a point of `O(q_{2n})` over an
`S`-algebra has the same matrix as the point over `R` it restricts to, hence the same orthogonal
automorphism of the split even space and the same Dickson invariant.

## Main definitions

* `TauCeti.QuadraticOrthogonal.splitDicksonKernelHopfIdeal`: the Hopf ideal of `SO(q_{2n})` in the
  coordinate Hopf algebra of `O(q_{2n})`.
* `TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme` and
  `TauCeti.QuadraticOrthogonal.splitDicksonKernelInclusion`: the group scheme `SO(q_{2n})` and its
  closed immersion into `O(q_{2n})`.
* `TauCeti.QuadraticOrthogonal.splitDicksonKernelPointsMulEquiv`: the points of `SO(q_{2n})` with
  values in `A` are the orthogonal automorphisms of the split even space over `A` with Dickson
  invariant `0`.
* `TauCeti.QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso` and
  `TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupSchemeBaseChangeIso`: the base change of
  `SO(q_{2n})` along `R → S` is `SO(q_{2n})` over `S`.

## Main results

* `TauCeti.QuadraticOrthogonal.mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff`: a point
  of `O(q_{2n})` lies in `SO(q_{2n})` exactly when its Dickson invariant is `0`.
* `TauCeti.QuadraticOrthogonal.map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal`: the
  base-change isomorphism of `O(q_{2n})` carries the base change of the Hopf ideal of `SO(q_{2n})`
  over `R` onto the Hopf ideal of `SO(q_{2n})` over `S`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: the definition (C.2.2) of `D_q` on p. 313, and
  Definition C.2.10 (p. 317), `SO(q) = ker D_q` in even rank.
-/

public section

open CategoryTheory
open TauCeti.QuadraticForm (splitForm coefficientMatrix_splitForm_map)

namespace TauCeti.QuadraticOrthogonal

universe u w

/-! ### The group scheme -/

section GroupScheme

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-- **The Hopf ideal of `SO(q_{2n})`**: the kernel Hopf ideal of the Dickson invariant
`D_q : O(q_{2n}) → ℤ/2ℤ`, in the coordinate Hopf algebra of `O(q_{2n})`. -/
noncomputable abbrev splitDicksonKernelHopfIdeal :
    HopfIdeal R (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) :=
  CommHopfAlgCat.kernelHopfIdeal (splitDicksonMap R n)

/-- The coordinate Hopf algebra of `SO(q_{2n})`. -/
noncomputable abbrev splitDicksonKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
    (splitDicksonKernelHopfIdeal R n)

/-- **The special orthogonal group scheme `SO(q_{2n})`** of the split form of rank `2n ≥ 2`: the
kernel of the Dickson invariant `D_q : O(q_{2n}) → ℤ/2ℤ`, a closed subgroup scheme of
`O(q_{2n})`. -/
noncomputable abbrev splitDicksonKernelGroupScheme :=
  CommHopfAlgCat.kernelSpec (splitDicksonMap R n)

/-- The closed-subgroup inclusion of `SO(q_{2n})` into `O(q_{2n})`. -/
noncomputable def splitDicksonKernelInclusion :
    splitDicksonKernelGroupScheme R n ⟶ groupScheme R (2 * n) (splitForm R (2 * n)) :=
  CommHopfAlgCat.kernelSpecι (splitDicksonMap R n)

/-- The inclusion of `SO(q_{2n})` into `O(q_{2n})` is a closed immersion. -/
instance isClosedImmersion_splitDicksonKernelInclusion :
    AlgebraicGeometry.IsClosedImmersion (splitDicksonKernelInclusion R n).hom.hom.left := by
  rw [splitDicksonKernelInclusion, CommHopfAlgCat.kernelSpecι_def]
  infer_instance

end GroupScheme

/-! ### Points -/

section Points

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {A : Type w} [CommRing A] [Algebra R A]

/-- **The points of `SO(q_{2n})` among those of `O(q_{2n})`**: a point of `O(q_{2n})` with values in
an `R`-algebra lies in the subgroup cut out by the Hopf ideal of `SO(q_{2n})` exactly when the
Dickson invariant of its orthogonal automorphism of the split even space is `0`. -/
theorem mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (splitDicksonKernelHopfIdeal R n)
        (CommAlgCat.of R A) ↔
      splitEvenDickson (splitPointsMulEquiv R n A p) = 0 := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff, ← mapDomain_splitDicksonMap_eq_one_iff,
    BialgHom.mapDomain_apply]

variable (R n A) in
/-- The points of `O(q_{2n})` cut out by the Hopf ideal of `SO(q_{2n})` are, as orthogonal
automorphisms of the split even space, the kernel of the Dickson invariant. -/
theorem map_splitPointsMulEquiv_quotientPointsSubgroup :
    (CommHopfAlgCat.quotientPointsSubgroup _ (splitDicksonKernelHopfIdeal R n)
        (CommAlgCat.of R A)).map (splitPointsMulEquiv R n A : _ →* _) =
      splitEvenDicksonKernel A n := by
  ext g
  simp [Subgroup.map_equiv_eq_comap_symm,
    mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff (A := A)]

variable (R n A) in
/-- **The points of `SO(q_{2n})`**: a point with values in an `R`-algebra `A` is an orthogonal
automorphism of the split even space over `A` with Dickson invariant `0`. -/
noncomputable def splitDicksonKernelPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := splitDicksonKernelCoordinateHopfAlgebra R n)
        (CommAlgCat.of R A) ≃*
      splitEvenDicksonKernel A n :=
  (CommHopfAlgCat.quotientPointsSubgroupIso _ (splitDicksonKernelHopfIdeal R n)
      (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    (Subgroup.congrOfMapEq (splitPointsMulEquiv R n A)
      (map_splitPointsMulEquiv_quotientPointsSubgroup R n A))

/-- Under the points identifications, the inclusion of `SO(q_{2n})` into `O(q_{2n})` is the
inclusion of the kernel of the Dickson invariant into the orthogonal group. -/
theorem coe_splitDicksonKernelPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := splitDicksonKernelCoordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    (splitDicksonKernelPointsMulEquiv R n A p :
        QuadraticMap.orthogonalGroup (splitEvenForm A n)) =
      splitPointsMulEquiv R n A
        (CommHopfAlgCat.quotientPointsHom _ (splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) p) := by
  simp only [splitDicksonKernelPointsMulEquiv, MulEquiv.trans_apply,
    Subgroup.coe_congrOfMapEq_apply]
  -- The component isomorphism sends a quotient point to its image among the points of `O(q_{2n})`.
  exact congrArg _
    (congrArg Subtype.val (CommHopfAlgCat.quotientPointsSubgroupIso_hom_apply _ _ _ p))

end Points

/-! ### Base change -/

section BaseChange

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

/-- A point of `O(q_{2n})` over `S` and the point over `R` it restricts to along the base-change
isomorphism have the same orthogonal automorphism of the split even space. -/
private theorem splitPointsMulEquiv_baseChangePointsMulEquiv (A : CommAlgCat.{u} S)
    (p : HopfAlgebra.points (R := S) (H := coordinateHopfAlgebra S (2 * n) (splitForm S (2 * n)))
      A) :
    splitPointsMulEquiv R n (CommAlgCat.restrictScalarsObj (algebraMap R S) A)
        (CommHopfAlgCat.baseChangePointsMulEquiv (K := S) A
          (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
          ((CommHopfAlgCat.Hom.mapPointsFunctor
            (coordinateHopfAlgebraBaseChangeIso
              (coefficientMatrix_splitForm_map R (2 * n) S)).hom).app A p)) =
      splitPointsMulEquiv S n A p := by
  set e := coordinateHopfAlgebraBaseChangeIso (coefficientMatrix_splitForm_map R (2 * n) S)
  -- The restricted point is the point of the presented base change along `e⁻¹`.
  have hp : CommHopfAlgCat.baseChangePointsMulEquiv (K := S) A
      (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      ((CommHopfAlgCat.Hom.mapPointsFunctor e.hom).app A p) =
      CommHopfAlgCat.baseChangeIsoPointsMulEquiv e.symm A p :=
    WithConv.ofConv_injective (AlgHom.ext fun h ↦
      ((CommHopfAlgCat.baseChangePointsMulEquiv_apply_apply _ _ _ h).trans
        (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ _ _)).trans
        (CommHopfAlgCat.baseChangeIsoPointsMulEquiv_apply_apply e.symm A p h).symm)
  -- Both points have the same matrix.
  have h := GeneralLinear.pointsMulEquiv_quotientPointsHom_baseChangeIsoPointsMulEquiv (2 * n)
    (definingHopfIdeal R (2 * n) (splitForm R (2 * n)))
    (definingHopfIdeal S (2 * n) (splitForm S (2 * n))) e.symm
    (mkQuotient_comp_coordinateHopfAlgebraBaseChangeIso_inv _) A p
  rw [pointsMulEquiv_coe, pointsMulEquiv_coe] at h
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  rw [hp, splitPointsMulEquiv_apply, splitPointsMulEquiv_apply]
  exact congrArg (fun (M : GL (Fin (2 * n)) A) ↦ splitFormIsometryEquiv A n
    ((M : Matrix (Fin (2 * n)) (Fin (2 * n)) A).mulVec ((splitFormIsometryEquiv A n).symm v))) h

variable [NeZero n]

/-- **Base change of the Hopf ideal of `SO(q_{2n})`**: the base-change isomorphism of `O(q_{2n})`
carries the base change of the Hopf ideal of `SO(q_{2n})` over `R` onto the Hopf ideal of
`SO(q_{2n})` over `S`. -/
theorem map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := S) (splitDicksonKernelHopfIdeal R n)).map
        (coordinateHopfAlgebraBaseChangeIso
          (coefficientMatrix_splitForm_map R (2 * n) S)).hom.hom =
      splitDicksonKernelHopfIdeal S n := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  ext p
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_baseChangeHopfIdeal_iff]
  refine (mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff
    (A := CommAlgCat.restrictScalarsObj (algebraMap R S) A) _).trans ?_
  rw [splitPointsMulEquiv_baseChangePointsMulEquiv]
  exact (mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff (A := A) p).symm

/-- **Base change of the coordinate Hopf algebra of `SO(q_{2n})`**: its scalar extension along
`R → S` is the coordinate Hopf algebra of `SO(q_{2n})` over `S`. -/
noncomputable def splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := S) (splitDicksonKernelCoordinateHopfAlgebra R n) ≅
      splitDicksonKernelCoordinateHopfAlgebra S n :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq _ _
    (coordinateHopfAlgebraBaseChangeIso (coefficientMatrix_splitForm_map R (2 * n) S))
    (map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal R S n)

/-- **Base change of `SO(q_{2n})`**: the base change of `SO(q_{2n})` along `R → S` is
`SO(q_{2n})` over `S`. -/
noncomputable def splitDicksonKernelGroupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapGrp.obj
        (splitDicksonKernelGroupScheme R n) ≅
      splitDicksonKernelGroupScheme S n :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (splitDicksonKernelCoordinateHopfAlgebra R n) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of S)).mapIso
      (splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R S n).symm.op

end BaseChange

end TauCeti.QuadraticOrthogonal
