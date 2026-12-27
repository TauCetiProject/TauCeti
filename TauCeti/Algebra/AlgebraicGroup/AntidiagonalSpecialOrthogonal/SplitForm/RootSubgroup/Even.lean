/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.RootSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Kernel

/-!
# Integral root subgroups of `SO(q_{2n})`

Let `q_{2n}` be the standard split form of even rank `2n ≥ 2` over a commutative ring `R`, with no
assumption on `2`. Its special orthogonal group scheme is the kernel of the Dickson invariant
(`TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme`), which in characteristic two is
smaller than `ker(det) ⊆ O(q_{2n})`. This file shows that the root subgroups
`x_α : 𝔾ₐ → ker(det) ⊆ O(q_{2n})`
(`TauCeti.AntidiagonalSpecialOrthogonal.splitFormRootSubgroup`) factor through `SO(q_{2n})`, as
closed immersions over every `R`.

The Dickson invariant of `x_α(a)` vanishes because `x_α(a)` is the image of the matrix `x_α(X)` over
`ℤ[X]`: there multiplication by `2` is injective, so determinant one suffices
(`TauCeti.QuadraticOrthogonal.splitEvenDickson_splitPointsMulEquiv_eq_zero_of_map`).

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `splitEvenDickson_splitPointsMulEquiv_eq_zero_of_eq_splitFormRootHom`: a point of `O(q_{2n})` with
  matrix `x_α(a)` has Dickson invariant `0`.
* `splitEvenRootSubgroupCoordinateMap` and `splitEvenRootSubgroup`: the coordinate morphism and the
  closed immersion `𝔾ₐ → SO(q_{2n})`.
* `pointsMulEquiv_quotientPointsHom_splitEvenRootSubgroupCoordinateMap` and
  `splitDicksonKernelPointsMulEquiv_splitEvenRootSubgroupCoordinateMap_apply`: on points, the root
  subgroup of `SO(q_{2n})` is `a ↦ x_α(a)`, as a matrix and as an automorphism of the split even
  space.
* `splitEvenRootSubgroupPoints`: the root subgroup as a homomorphism of groups of Hopf points, with
  matrices `pointsMulEquiv_quotientPointsHom_splitEvenRootSubgroupPoints`.
* `splitEvenRootSubgroup_comp_splitDicksonKernelInclusion`: the root subgroups of `SO(q_{2n})` and
  of `ker(det)` agree in `O(q_{2n})`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Definition C.2.10 (p. 317), for
  `SO(q) = ker D_q` in even rank.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the root subgroups of the
  orthogonal groups in the antidiagonal model.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix Polynomial WithConv
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u w

variable {n : ℕ} (α : SplitFormRootIndex (2 * n))

variable (R : Type u) [CommRing R]

variable [NeZero n]

/-- **The root matrices of even rank have Dickson invariant `0`**: a point of `O(q_{2n})` with
matrix `x_α(a)` has Dickson invariant `0`, over every commutative ring. -/
theorem splitEvenDickson_splitPointsMulEquiv_eq_zero_of_eq_splitFormRootHom {A : Type w}
    [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) {a : Multiplicative A}
    (hp : (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p :
      GL (Fin (2 * n)) A) = splitFormRootHom α A a) :
    splitEvenDickson (QuadraticOrthogonal.splitPointsMulEquiv R n A p) = 0 := by
  -- `x_α(a)` is the image of `x_α(X)` along the ring homomorphism `ℤ[X] → A` sending `X` to `a`.
  let _ : Algebra ℤ[X] A := (aeval (R := ℤ) a.toAdd).toRingHom.toAlgebra
  have ha : algebraMap ℤ[X] A X = a.toAdd := aeval_X a.toAdd
  obtain ⟨hmem, hdet⟩ := (QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff _).mp
    (splitFormRootHom_mem_detKernelPointsSubgroup α ℤ[X] (Multiplicative.ofAdd (X : ℤ[X])))
  refine QuadraticOrthogonal.splitEvenDickson_splitPointsMulEquiv_eq_zero_of_map
    (IsSMulRegular.of_ne_zero two_ne_zero) p hmem hdet (hp.trans (Units.ext ?_))
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, coe_splitFormRootHom, coe_splitFormRootHom, toAdd_ofAdd,
    ← ha, ← map_splitFormRootMatrix, Matrix.map_apply]

/-- The Hopf ideal of `SO(q_{2n})` in the coordinate Hopf algebra of `O(q_{2n})` vanishes on every
root subgroup. -/
theorem splitDicksonKernelHopfIdeal_toIdeal_le_ker_splitFormRootSubgroupCoordinateMap :
    (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n).toIdeal ≤
      RingHom.ker (CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) ≫
        splitFormRootSubgroupCoordinateMap α R).hom.toAlgHom.toRingHom := by
  set f := CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
    (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n) (splitForm R (2 * n))) ≫
      splitFormRootSubgroupCoordinateMap α R
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _
    (CommAlgCat.of R (AdditiveGroup.coordinateHopfAlgebra R)) (toConv f.hom.toAlgHom)).mp ?_
  refine (QuadraticOrthogonal.mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff _).mpr ?_
  -- The point of `O(q_{2n})` in question is the generic point of the root subgroup.
  refine splitEvenDickson_splitPointsMulEquiv_eq_zero_of_eq_splitFormRootHom α R
    (toConv f.hom.toAlgHom) (a := Multiplicative.ofAdd (SymmetricAlgebra.ι R R 1)) ?_
  have hquot := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.definingHopfIdeal R (2 * n) (splitForm R (2 * n))) f _
    (CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc _ _ _)
    (CommAlgCat.of R (AdditiveGroup.coordinateHopfAlgebra R)) (toConv (AlgHom.id R _))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f, AlgHom.id_comp, AlgHom.id_comp] at hquot
  rw [← QuadraticOrthogonal.pointsMulEquiv_coe, ← hquot, GeneralLinear.pointsMulEquiv_apply]
  exact pointToGeneralLinear_mkQuotient_comp_splitFormRootSubgroupCoordinateMap α R

/-- **The coordinate morphism of the root subgroup** `x_α : 𝔾ₐ → SO(q_{2n})`: that of
`x_α : 𝔾ₐ → O(q_{2n})`, factored through the kernel of the Dickson invariant. Its direction is
opposite to the represented group-scheme morphism. -/
noncomputable def splitEvenRootSubgroupCoordinateMap :
    QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n ⟶
      AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.liftQuotient (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) _
    (splitDicksonKernelHopfIdeal_toIdeal_le_ker_splitFormRootSubgroupCoordinateMap α R)

/-- Restricting functions from `O(q_{2n})` to `SO(q_{2n})` and then to the root subgroup agrees with
restricting them to `ker(det)` and then to the root subgroup. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_splitEvenRootSubgroupCoordinateMap :
    CommHopfAlgCat.mkQuotient
        (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) ≫
        splitEvenRootSubgroupCoordinateMap α R =
      CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) ≫
        splitFormRootSubgroupCoordinateMap α R :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- The coordinate morphism of a root subgroup of `SO(q_{2n})` is surjective. -/
theorem splitEvenRootSubgroupCoordinateMap_surjective :
    Function.Surjective (splitEvenRootSubgroupCoordinateMap α R).hom :=
  CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _
    ((splitFormRootSubgroupCoordinateMap_surjective α R).comp
      (CommHopfAlgCat.quotientMapOfLe_surjective _ _))

/-- **The root subgroup of `SO(q_{2n})` on points**: under the inclusion of `SO(q_{2n})` into
`O(q_{2n})`, the point of `SO(q_{2n})` attached to a point `f` of `𝔾ₐ` has matrix `x_α(a)`, where
`a` is the additive parameter of `f`. -/
@[simp↓]
theorem pointsMulEquiv_quotientPointsHom_splitEvenRootSubgroupCoordinateMap {A : Type w}
    [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R)
      (CommAlgCat.of R A)) :
    (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A)
          (toConv (f.ofConv.comp (splitEvenRootSubgroupCoordinateMap α R).hom))) :
      GL (Fin (2 * n)) A) = splitFormRootHom α A (AdditiveGroup.gaPointsMulEquiv f) := by
  -- The point of `GL_{2n}` factors through `SO(q_{2n})`, `O(q_{2n})` and `ker(det)`.
  have hSO := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) (splitEvenRootSubgroupCoordinateMap α R)
    _ (mkQuotient_comp_splitEvenRootSubgroupCoordinateMap α R) (CommAlgCat.of R A) f
  have hO := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.definingHopfIdeal R (2 * n) (splitForm R (2 * n))) _ _
    (CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc _
      (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
        (splitForm R (2 * n))) (splitFormRootSubgroupCoordinateMap α R)) (CommAlgCat.of R A) f
  have hdet := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.detKernelHopfIdeal R (2 * n) (splitForm R (2 * n)))
    (splitFormRootSubgroupCoordinateMap α R) _ rfl (CommAlgCat.of R A) f
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (splitEvenRootSubgroupCoordinateMap α R)]
    at hSO
  rw [← QuadraticOrthogonal.pointsMulEquiv_coe, ← hSO, ← hO, hdet,
    mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app,
    QuadraticOrthogonal.detKernelPointsMulEquiv_coe,
    detKernelPointsMulEquiv_splitFormRootSubgroupPoints, coe_splitFormRootPoints]

/-- **The root subgroup of `SO(q_{2n})` acts by the root matrix**: the orthogonal automorphism of
the split even space attached to a point `f` of `𝔾ₐ` is multiplication by `x_α(a)` in the
coordinates of `TauCeti.splitFormIsometryEquiv`, where `a` is the additive parameter of `f`. -/
@[simp↓]
theorem splitDicksonKernelPointsMulEquiv_splitEvenRootSubgroupCoordinateMap_apply {A : Type w}
    [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R)
      (CommAlgCat.of R A)) (v : SplitEvenSpace A n) :
    ((QuadraticOrthogonal.splitDicksonKernelPointsMulEquiv R n A
        (toConv (f.ofConv.comp (splitEvenRootSubgroupCoordinateMap α R).hom)) :
          QuadraticMap.orthogonalGroup (splitEvenForm A n)) :
        SplitEvenSpace A n ≃ₗ[A] SplitEvenSpace A n) v =
      splitFormIsometryEquiv A n
        (splitFormRootMatrix α (AdditiveGroup.gaPointsMulEquiv f).toAdd *ᵥ
          (splitFormIsometryEquiv A n).symm v) := by
  rw [QuadraticOrthogonal.coe_splitDicksonKernelPointsMulEquiv,
    QuadraticOrthogonal.splitPointsMulEquiv_apply,
    pointsMulEquiv_quotientPointsHom_splitEvenRootSubgroupCoordinateMap, coe_splitFormRootHom]

/-- The root subgroup `x_α : 𝔾ₐ → SO(q_{2n})` on Hopf points. -/
noncomputable def splitEvenRootSubgroupPoints {A : Type w} [CommRing A] [Algebra R A] :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n →ₐ[R] A) :=
  ((CommHopfAlgCat.Hom.mapPointsFunctor (splitEvenRootSubgroupCoordinateMap α R)).app
    (CommAlgCat.of R A)).hom

/-- The root subgroup on Hopf points is precomposition with its coordinate morphism. -/
theorem splitEvenRootSubgroupPoints_apply {A : Type w} [CommRing A] [Algebra R A]
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    splitEvenRootSubgroupPoints α R f =
      toConv (f.ofConv.comp (splitEvenRootSubgroupCoordinateMap α R).hom) :=
  CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ (CommAlgCat.of R A) f

/-- **The matrix of a point of the root subgroup of `SO(q_{2n})`**: under the inclusion of
`SO(q_{2n})` into `O(q_{2n})`, the point `splitEvenRootSubgroupPoints α R f` has matrix `x_α(a)`,
where `a` is the additive parameter of `f`. -/
@[simp↓]
theorem pointsMulEquiv_quotientPointsHom_splitEvenRootSubgroupPoints {A : Type w} [CommRing A]
    [Algebra R A] (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) (splitEvenRootSubgroupPoints α R f)) : GL (Fin (2 * n)) A) =
      splitFormRootHom α A (AdditiveGroup.gaPointsMulEquiv f) := by
  rw [splitEvenRootSubgroupPoints_apply,
    pointsMulEquiv_quotientPointsHom_splitEvenRootSubgroupCoordinateMap]

/-- **The root subgroup** `x_α : 𝔾ₐ → SO(q_{2n})`, as a morphism of affine group schemes over an
arbitrary commutative ring. -/
noncomputable def splitEvenRootSubgroup :
    AdditiveGroup.groupScheme R ⟶ QuadraticOrthogonal.splitDicksonKernelGroupScheme R n :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (hopfSpec (CommRingCat.of R)).map (splitEvenRootSubgroupCoordinateMap α R).op

/-- The root subgroup is relative spectrum applied contravariantly to its coordinate morphism. -/
theorem splitEvenRootSubgroup_def :
    splitEvenRootSubgroup α R =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (hopfSpec (CommRingCat.of R)).map (splitEvenRootSubgroupCoordinateMap α R).op :=
  (rfl)

/-- **Each root subgroup is a closed subgroup scheme** of `SO(q_{2n})`. -/
instance isClosedImmersion_splitEvenRootSubgroup :
    IsClosedImmersion (splitEvenRootSubgroup α R).hom.hom.left := by
  rw [splitEvenRootSubgroup_def]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff
    (AdditiveGroup.groupScheme_def R) _).mpr (splitEvenRootSubgroupCoordinateMap_surjective α R)

/-- **The root subgroups of `SO(q_{2n})` and of `ker(det)` agree in `O(q_{2n})`.** -/
@[reassoc (attr := simp)]
theorem splitEvenRootSubgroup_comp_splitDicksonKernelInclusion :
    splitEvenRootSubgroup α R ≫ QuadraticOrthogonal.splitDicksonKernelInclusion R n =
      splitFormRootSubgroup α R ≫
        CommHopfAlgCat.quotientSpecMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) := by
  rw [splitEvenRootSubgroup_def, splitFormRootSubgroup_def,
    QuadraticOrthogonal.splitDicksonKernelInclusion_def, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecMapOfLe_def, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    mkQuotient_comp_splitEvenRootSubgroupCoordinateMap]

end TauCeti.AntidiagonalSpecialOrthogonal
