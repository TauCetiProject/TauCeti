/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate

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
* `TauCeti.QuadraticOrthogonal.splitEvenDickson_splitPointsMulEquiv_eq_zero_of_map`: a point of
  `O(q_{2n})` whose matrix lifts to one preserving `q_{2n}` with determinant `1`, over a ring in
  which `2` is regular, has Dickson invariant `0`.
* `TauCeti.QuadraticOrthogonal.map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal`: the
  base-change isomorphism of `O(q_{2n})` carries the base change of the Hopf ideal of `SO(q_{2n})`
  over `R` onto the Hopf ideal of `SO(q_{2n})` over `S`.
* `TauCeti.QuadraticOrthogonal.map_splitDicksonKernelInclusion_comp_groupSchemeBaseChangeIso_hom`:
  along the base-change isomorphisms, the base change of the inclusion of `SO(q_{2n})` into
  `O(q_{2n})` is the inclusion over `S`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: the definition (C.2.2) of `D_q` on p. 313, and
  Definition C.2.10 (p. 317), `SO(q) = ker D_q` in even rank.
-/

public section

open CategoryTheory
open TauCeti.QuadraticForm (splitForm coefficientMatrix_splitForm_map)

namespace TauCeti.QuadraticOrthogonal

universe u v w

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

/-- The inclusion of `SO(q_{2n})` into `O(q_{2n})` is the inclusion of the kernel of the Dickson
invariant, so the API of `TauCeti.CommHopfAlgCat.kernelSpecι` applies to it. -/
theorem splitDicksonKernelInclusion_def :
    splitDicksonKernelInclusion R n = CommHopfAlgCat.kernelSpecι (splitDicksonMap R n) :=
  (rfl)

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
@[simp]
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
@[simp]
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

/-- **Determinant one gives Dickson invariant `0` for matrices that lift to a ring in which `2` is
regular.** If the matrix of a point `p` of `O(q_{2n})` with values in `A` is the image of a matrix
over `S` that preserves `q_{2n}` and has determinant `1`, and multiplication by `2` is injective on
`S`, then the Dickson invariant of `p` is `0`. The lift is needed: over `𝔽₂` the swap of the two
coordinates preserves `q₂ = xy` and has determinant `1` and Dickson invariant `1`. -/
theorem splitEvenDickson_splitPointsMulEquiv_eq_zero_of_map {S : Type v} [CommRing S] [Algebra S A]
    (h2 : IsSMulRegular S (2 : S))
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A))
    {g : Matrix.GeneralLinearGroup (Fin (2 * n)) S}
    (hg : g ∈ pointsSubgroup S (2 * n) (splitForm S (2 * n)) S)
    (hdet : (g : Matrix (Fin (2 * n)) (Fin (2 * n)) S).det = 1)
    (hp : (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p :
        Matrix.GeneralLinearGroup (Fin (2 * n)) A) =
      Matrix.GeneralLinearGroup.map (algebraMap S A) g) :
    splitEvenDickson (splitPointsMulEquiv R n A p) = 0 := by
  -- The point of `O(q_{2n})` over `S` with matrix `g`.
  let r := (pointsMulEquiv S (2 * n) (splitForm S (2 * n)) S).symm ⟨g, hg⟩
  have hr : (pointsMulEquiv S (2 * n) (splitForm S (2 * n)) S r :
      Matrix.GeneralLinearGroup (Fin (2 * n)) S) = g :=
    congrArg Subtype.val (MulEquiv.apply_symm_apply _ _)
  have h0 : splitEvenDickson (splitPointsMulEquiv S n S r) = 0 := by
    have h := det_eq_one_sub_two_mul_splitEvenDickson (splitPointsMulEquiv S n S r)
    rw [← det_pointsMulEquiv_eq_det_splitPointsMulEquiv, hr, hdet] at h
    refine h2 ?_
    simp only [smul_eq_mul, mul_zero]
    linear_combination h
  rw [splitEvenDickson_of_splitEvenSpaceBaseChange (splitPointsMulEquiv S n S r) _ fun v ↦ ?_, h0,
    map_zero]
  -- Both automorphisms act by `g`, over `S` and over `A`.
  obtain ⟨y, rfl⟩ := (splitFormIsometryEquiv S n).toLinearEquiv.surjective v
  simp only [QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  rw [splitPointsMulEquiv_apply, splitPointsMulEquiv_apply, hr, hp,
    splitEvenSpaceBaseChange_splitFormIsometryEquiv,
    splitEvenSpaceBaseChange_splitFormIsometryEquiv, QuadraticMap.IsometryEquiv.symm_apply_apply,
    QuadraticMap.IsometryEquiv.symm_apply_apply]
  congr 1
  funext i
  exact RingHom.map_mulVec (algebraMap S A) _ y i

end Points

/-! ### Base change -/

section BaseChangeCoordinate

variable (R : Type u) (S : Type max u v) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)
  [NeZero n]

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

/-- The base-change isomorphism of the coordinate Hopf algebra of `SO(q_{2n})` is compatible with
the quotient morphisms from the coordinate Hopf algebras of `O(q_{2n})`. -/
@[simp]
theorem baseChangeMap_mkQuotient_comp_splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := S)
        (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
          (splitDicksonKernelHopfIdeal R n)) ≫
        (splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R S n).hom =
      (coordinateHopfAlgebraBaseChangeIso (coefficientMatrix_splitForm_map R (2 * n) S)).hom ≫
        CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra S (2 * n) (splitForm S (2 * n)))
          (splitDicksonKernelHopfIdeal S n) :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom _ _ _
    (map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal R S n)

/-- The inverse base-change isomorphism of the coordinate Hopf algebra of `SO(q_{2n})` is
compatible with the quotient morphisms from the coordinate Hopf algebras of `O(q_{2n})`. -/
@[reassoc]
theorem mkQuotient_comp_splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_inv :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra S (2 * n) (splitForm S (2 * n)))
          (splitDicksonKernelHopfIdeal S n) ≫
        (splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R S n).inv =
      (coordinateHopfAlgebraBaseChangeIso (coefficientMatrix_splitForm_map R (2 * n) S)).inv ≫
        CommHopfAlgCat.baseChangeMap (K := S)
          (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
            (splitDicksonKernelHopfIdeal R n)) :=
  CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIsoOfMapEq_inv _ _ _
    (map_baseChangeHopfIdeal_splitDicksonKernelHopfIdeal R S n)

end BaseChangeCoordinate

section BaseChangeGroupScheme

/- The coordinate results above are stated for `S : Type (max u v)`. Below `S : Type u`, and they
are applied with `v = u` written out (`.{u, u}`): left implicit, the level constraint
`max u ?v = u` makes elaboration compare the coordinate isomorphisms by unfolding them. -/

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) [NeZero n]

/-- **Base change of `SO(q_{2n})`**: the base change of `SO(q_{2n})` along `R → S` is
`SO(q_{2n})` over `S`. -/
noncomputable def splitDicksonKernelGroupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapGrp.obj
        (splitDicksonKernelGroupScheme R n) ≅
      splitDicksonKernelGroupScheme S n :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := S)
      (splitDicksonKernelCoordinateHopfAlgebra R n) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of S)).mapIso
      (splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso.{u, u} R S n).symm.op

/-- The base-change isomorphism of `SO(q_{2n})` is the comparison of Hopf spectra followed by the
spectrum of the inverse base-change isomorphism of coordinate Hopf algebras. -/
theorem splitDicksonKernelGroupSchemeBaseChangeIso_def :
    splitDicksonKernelGroupSchemeBaseChangeIso R S n =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (S := S)
          (splitDicksonKernelCoordinateHopfAlgebra R n) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of S)).mapIso
          (splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso.{u, u} R S n).symm.op :=
  (rfl)

/-- **Base change of `SO(q_{2n})` is compatible with the inclusions.** Along the base-change
isomorphisms of `SO(q_{2n})` and `O(q_{2n})`, the base change of the inclusion of `SO(q_{2n})` into
`O(q_{2n})` over `R` is the inclusion over `S`. -/
@[reassoc]
theorem map_splitDicksonKernelInclusion_comp_groupSchemeBaseChangeIso_hom :
    (Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapGrp.map
          (splitDicksonKernelInclusion R n) ≫
        (groupSchemeBaseChangeIso (coefficientMatrix_splitForm_map R (2 * n) S)).hom =
      (splitDicksonKernelGroupSchemeBaseChangeIso R S n).hom ≫ splitDicksonKernelInclusion S n := by
  rw [splitDicksonKernelInclusion_def, splitDicksonKernelInclusion_def,
    CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecι_def,
    groupSchemeBaseChangeIso_def, GeneralLinear.hopfIdealBaseChangeIso_def,
    splitDicksonKernelGroupSchemeBaseChangeIso_def]
  exact AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_trans_hom_naturality _ _ _ _
    (baseChangeMap_mkQuotient_comp_splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom.{u, u}
      R S n)

end BaseChangeGroupScheme

end TauCeti.QuadraticOrthogonal
