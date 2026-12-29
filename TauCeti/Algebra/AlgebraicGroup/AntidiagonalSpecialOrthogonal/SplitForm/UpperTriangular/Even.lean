/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Kernel

/-!
# The upper triangular subgroup of `SO(q_{2n})` over every ring

Let `q_{2n}` be the standard split form of even rank `2n ≥ 2` over a commutative ring `R`, with no
assumption on `2`. Its special orthogonal group scheme is the kernel of the Dickson invariant
(`TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme`), a subgroup of
`ker(det) ⊆ O(q_{2n})` which is proper in characteristic two. This file shows that the upper
triangular subgroup `B` of `ker(det) ⊆ O(q_{2n})`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.groupScheme`) lies in `SO(q_{2n})`,
over every `R`, and describes it by a Hopf ideal of the coordinate Hopf algebra of `SO(q_{2n})`.

An upper triangular matrix of determinant one preserving `q_{2n}` over a ring `A` has Dickson
invariant `0` because it lifts to such a matrix over the monoid algebra `ℤ[A]` of the multiplicative
monoid of `A`, along the ring homomorphism `ℤ[A] → A` that is the identity on `A`. Units lift along
this map, so
`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.pointsSubgroupMap_surjective`
applies, and multiplication by `2` is injective on `ℤ[A]`, so determinant one suffices there.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular`:

* `splitEvenDickson_splitPointsMulEquiv_eq_zero_of_mem_pointsSubgroup`: upper triangular points of
  `ker(det) ⊆ O(q_{2n})` have Dickson invariant `0`.
* `evenCoordinateMap` and `evenInclusion`: the closed immersion `B → SO(q_{2n})`, compatible with
  the inclusions into `O(q_{2n})` (`evenInclusion_comp_splitDicksonKernelInclusion`).
* `evenHopfIdeal`: the Hopf ideal of `B` in the coordinate Hopf algebra of `SO(q_{2n})`, with
  `mem_quotientPointsSubgroup_evenHopfIdeal_iff`: a point of `SO(q_{2n})` lies in `B` exactly when
  its matrix is upper triangular.

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `splitEvenDetKernelRestriction`: the coordinate morphism of the closed immersion
  `SO(q_{2n}) → ker(det)`, with `splitEvenDetKernelRestriction_comp` to compare morphisms out of
  the two coordinate algebras.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Definition C.2.10 (p. 317), for
  `SO(q) = ker D_q` in even rank.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular

universe u w

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-! ### The Dickson invariant of an upper triangular matrix -/

variable {R n} in
/-- **Upper triangular points of `ker(det) ⊆ O(q_{2n})` have Dickson invariant `0`**, over every
commutative ring. -/
theorem splitEvenDickson_splitPointsMulEquiv_eq_zero_of_mem_pointsSubgroup {A : Type w}
    [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A))
    (hp : (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A p :
      GL (Fin (2 * n)) A) ∈ pointsSubgroup (2 * n) A) :
    splitEvenDickson (QuadraticOrthogonal.splitPointsMulEquiv R n A p) = 0 := by
  -- The ring homomorphism `ℤ[A] → A` that is the identity on `A`.
  let f : MonoidAlgebra ℤ A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)
  have hf (a : A) : f (MonoidAlgebra.of ℤ A a) = a := by simp [f]
  let _ : Algebra (MonoidAlgebra ℤ A) A := f.toRingHom.toAlgebra
  obtain ⟨g, hg⟩ := pointsSubgroupMap_surjective (l := 2 * n) f.toRingHom
    (fun a ↦ ⟨_, hf a⟩) (fun u ↦ ⟨Units.map (MonoidAlgebra.of ℤ A) u, Units.ext (hf u)⟩) ⟨_, hp⟩
  have hmem := (Subgroup.mem_inf.mp
    ((pointsSubgroup_eq_inf (l := 2 * n) (MonoidAlgebra ℤ A)).le g.property)).1
  obtain ⟨hq, hdet⟩ := (QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff _).mp hmem
  have h2 : IsSMulRegular (MonoidAlgebra ℤ A) (2 : MonoidAlgebra ℤ A) := fun x y hxy ↦ by
    have h : (2 : ℤ) • x = (2 : ℤ) • y := by
      simpa only [smul_eq_mul, two_mul, two_zsmul] using hxy
    exact smul_right_injective _ two_ne_zero h
  refine QuadraticOrthogonal.splitEvenDickson_splitPointsMulEquiv_eq_zero_of_map h2 p hq hdet ?_
  -- The algebra map `ℤ[A] → A` is `f` by definition.
  exact (congrArg Subtype.val hg).symm.trans (coe_pointsSubgroupMap _ _)

/-! ### The inclusion into `SO(q_{2n})` -/

/-- The Hopf ideal of `SO(q_{2n})` in the coordinate Hopf algebra of `O(q_{2n})` vanishes on the
upper triangular subgroup of `ker(det) ⊆ O(q_{2n})`. -/
theorem splitDicksonKernelHopfIdeal_toIdeal_le_ker_coordinateMap :
    (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n).toIdeal ≤
      RingHom.ker (CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) ≫
        coordinateMap R (2 * n)).hom.toAlgHom.toRingHom := by
  refine QuadraticOrthogonal.splitDicksonKernelHopfIdeal_toIdeal_le_ker_of_dickson_eq_zero _
    fun p hp ↦ splitEvenDickson_splitPointsMulEquiv_eq_zero_of_mem_pointsSubgroup p ?_
  -- The matrix of the generic point of the upper triangular subgroup is upper triangular.
  have hcoe := pointsMulEquiv_coe R (2 * n) (toConv (AlgHom.id R (coordinateHopfAlgebra R (2 * n))))
  rw [CommHopfAlgCat.quotientPointsHom_apply, ofConv_toConv, AlgHom.id_comp,
    GeneralLinear.pointsMulEquiv_apply] at hcoe
  rw [hp, mkQuotient_comp_coordinateMap]
  exact hcoe ▸ Subtype.property _

/-- **Restriction of functions from `SO(q_{2n})` to its upper triangular subgroup**, for every
commutative base ring. -/
noncomputable def evenCoordinateMap :
    QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n ⟶
      coordinateHopfAlgebra R (2 * n) :=
  CommHopfAlgCat.liftQuotient (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) _
    (splitDicksonKernelHopfIdeal_toIdeal_le_ker_coordinateMap R n)

/-- Restricting functions from `O(q_{2n})` to `SO(q_{2n})` and then to the upper triangular subgroup
agrees with restricting them to `ker(det)` and then to the upper triangular subgroup. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_evenCoordinateMap :
    CommHopfAlgCat.mkQuotient
        (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) ≫ evenCoordinateMap R n =
      CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) ≫
        coordinateMap R (2 * n) :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- Restriction of functions from `SO(q_{2n})` to its upper triangular subgroup is surjective. -/
theorem evenCoordinateMap_surjective : Function.Surjective (evenCoordinateMap R n).hom := by
  refine CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _ ?_
  rw [coordinateMap_def]
  exact (CommHopfAlgCat.quotientMapOfLe_surjective _ _).comp
    (CommHopfAlgCat.quotientMapOfLe_surjective _ _)

/-- **The inclusion of the upper triangular subgroup into `SO(q_{2n})`**, over every commutative
ring. -/
noncomputable def evenInclusion :
    groupScheme R (2 * n) ⟶ QuadraticOrthogonal.splitDicksonKernelGroupScheme R n :=
  (hopfSpec (CommRingCat.of R)).map (evenCoordinateMap R n).op

/-- The inclusion into `SO(q_{2n})` is relative spectrum applied to its coordinate morphism. -/
theorem evenInclusion_def :
    evenInclusion R n = (hopfSpec (CommRingCat.of R)).map (evenCoordinateMap R n).op :=
  (rfl)

/-- **The upper triangular subgroup is a closed subgroup scheme of `SO(q_{2n})`.** -/
instance isClosedImmersion_evenInclusion :
    IsClosedImmersion (evenInclusion R n).hom.hom.left := by
  rw [evenInclusion_def, CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff]
  exact evenCoordinateMap_surjective R n

/-- **The inclusions of the upper triangular subgroup into `SO(q_{2n})` and into `ker(det)` agree in
`O(q_{2n})`.** -/
@[reassoc (attr := simp)]
theorem evenInclusion_comp_splitDicksonKernelInclusion :
    evenInclusion R n ≫ QuadraticOrthogonal.splitDicksonKernelInclusion R n =
      inclusion R (2 * n) ≫
        CommHopfAlgCat.quotientSpecMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) := by
  simpa only [evenInclusion_def, inclusion_def, coordinateMap_def,
    QuadraticOrthogonal.splitDicksonKernelInclusion_def, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecMapOfLe_def, op_comp,
    Functor.map_comp] using
    congrArg (fun f ↦ (hopfSpec (CommRingCat.of R)).map f.op)
      (mkQuotient_comp_evenCoordinateMap R n)

/-! ### The Hopf ideal in the coordinate Hopf algebra of `SO(q_{2n})` -/

/-- Restriction of functions from `GL_{2n}` to `SO(q_{2n})`, through `O(q_{2n})`. -/
noncomputable def evenRestriction :
    GeneralLinear.coordinateHopfAlgebra R (2 * n) ⟶
      QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n :=
  CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R (2 * n))
      (QuadraticOrthogonal.definingHopfIdeal R (2 * n) (splitForm R (2 * n))) ≫
    CommHopfAlgCat.mkQuotient _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)

/-- Restriction from `GL_{2n}` to `SO(q_{2n})` is the composite of the quotient maps through the
coordinate Hopf algebra of `O(q_{2n})`. -/
theorem evenRestriction_def :
    evenRestriction R n =
      CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal R (2 * n) (splitForm R (2 * n))) ≫
        CommHopfAlgCat.mkQuotient _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) :=
  (rfl)

/-- Restriction of functions from `GL_{2n}` to `SO(q_{2n})` is surjective. -/
theorem evenRestriction_surjective : Function.Surjective (evenRestriction R n).hom := by
  rw [evenRestriction_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (CommHopfAlgCat.mkQuotient_surjective _ _).comp (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- Restricting from `GL_{2n}` to `SO(q_{2n})` and then to the upper triangular subgroup is the
quotient map of the defining Hopf ideal. -/
@[reassoc (attr := simp)]
theorem evenRestriction_comp_evenCoordinateMap :
    evenRestriction R n ≫ evenCoordinateMap R n =
      CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R (2 * n))
        (definingHopfIdeal R (2 * n)) := by
  rw [evenRestriction_def, Category.assoc, mkQuotient_comp_evenCoordinateMap,
    CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc, mkQuotient_comp_coordinateMap]

/-- **The Hopf ideal of `SO(q_{2n})` cutting out the upper triangular subgroup**: the image of the
upper triangular Hopf ideal of `GL_{2n}` under restriction of functions. -/
noncomputable def evenHopfIdeal :
    HopfIdeal R (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n) :=
  (GeneralLinear.UpperTriangular.definingHopfIdeal R (2 * n)).map (evenRestriction R n).hom

/-- The Hopf ideal of the upper triangular subgroup of `SO(q_{2n})` is the image of the upper
triangular Hopf ideal of `GL_{2n}`. -/
theorem evenHopfIdeal_def :
    evenHopfIdeal R n =
      (GeneralLinear.UpperTriangular.definingHopfIdeal R (2 * n)).map (evenRestriction R n).hom :=
  (rfl)

/-- The Hopf ideal of the upper triangular subgroup of `SO(q_{2n})` is generated by the restrictions
of the matrix coordinates strictly below the diagonal. -/
theorem evenHopfIdeal_toIdeal :
    (evenHopfIdeal R n).toIdeal =
      Ideal.span ((evenRestriction R n).hom ''
        GeneralLinear.UpperTriangular.definingRelationSet R (2 * n)) := by
  rw [evenHopfIdeal_def, HopfIdeal.map_toIdeal,
    GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal, Ideal.map_span, RingHom.coe_coe]

/-- Restricting a point of `SO(q_{2n})` to functions on `GL_{2n}` gives the matrix of the
corresponding point of `O(q_{2n})`. -/
theorem pointsMulEquiv_mapPointsFunctor_evenRestriction {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    GeneralLinear.pointsMulEquiv (2 * n)
        ((CommHopfAlgCat.Hom.mapPointsFunctor (evenRestriction R n)).app (CommAlgCat.of R A) p) =
      (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) p) : GL (Fin (2 * n)) A) := by
  have hO := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.definingHopfIdeal R (2 * n) (splitForm R (2 * n))) _ _
    (evenRestriction_def R n).symm (CommAlgCat.of R A) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (CommHopfAlgCat.mkQuotient _ _)] at hO
  rw [← QuadraticOrthogonal.pointsMulEquiv_coe, CommHopfAlgCat.quotientPointsHom_apply _ _ _ p, hO]

/-- Functions on `GL_{2n}` vanishing on `ker(det) ⊆ O(q_{2n})` vanish on `SO(q_{2n})`: the points of
`SO(q_{2n})` have determinant one. -/
theorem evenRestriction_eq_zero_of_mem {x : GeneralLinear.coordinateHopfAlgebra R (2 * n)}
    (hx : x ∈ QuadraticOrthogonal.detKernelHopfIdeal R (2 * n) (splitForm R (2 * n))) :
    (evenRestriction R n).hom x = 0 := by
  have hdet : (QuadraticOrthogonal.detKernelHopfIdeal R (2 * n) (splitForm R (2 * n))).toIdeal ≤
      RingHom.ker (evenRestriction R n).hom.toAlgHom.toRingHom := by
    rw [← GeneralLinear.pointToGeneralLinear_mem_hopfIdealPointsSubgroup_iff_toIdeal_le_ker,
      QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal,
      ← GeneralLinear.pointsMulEquiv_apply]
    -- The generic point of `SO(q_{2n})`.
    have h := QuadraticOrthogonal.pointsMulEquiv_quotientPointsHom_mem_detKernelPointsSubgroup
      (n := n) (toConv (AlgHom.id R _))
    rwa [← pointsMulEquiv_mapPointsFunctor_evenRestriction,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ofConv_toConv, AlgHom.id_comp] at h
  exact hdet hx

/-- **The inverse image in `O(GL_{2n})` of the Hopf ideal of the upper triangular subgroup of
`SO(q_{2n})` is its defining Hopf ideal.** So the closed subgroup of `SO(q_{2n})` cut out by
`evenHopfIdeal` is the upper triangular subgroup of `ker(det) ⊆ O(q_{2n})`. -/
theorem comapOfSurjective_evenHopfIdeal :
    (evenHopfIdeal R n).comapOfSurjective (evenRestriction R n).hom
        (evenRestriction_surjective R n) = definingHopfIdeal R (2 * n) := by
  have hker (x : GeneralLinear.coordinateHopfAlgebra R (2 * n)) :
      (evenRestriction R n).hom x = 0 → x ∈ definingHopfIdeal R (2 * n) := fun hx ↦ by
    have h := congrArg (evenCoordinateMap R n).hom hx
    rw [map_zero, ← BialgHom.comp_apply, ← _root_.CommHopfAlgCat.hom_comp,
      evenRestriction_comp_evenCoordinateMap, CommHopfAlgCat.mkQuotient_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, HopfIdeal.mem_toIdeal] at h
    exact h
  rw [evenHopfIdeal_def, HopfIdeal.comapOfSurjective_map]
  refine le_antisymm
    (sup_le ?_ fun x hx ↦ hker x (HopfIdeal.mem_kerOfSurjective _ _ |>.mp hx)) ?_
  · rw [definingHopfIdeal_def]
    exact le_sup_right
  · rw [definingHopfIdeal_def, sup_comm]
    exact sup_le_sup_left
      (fun x hx ↦ HopfIdeal.mem_kerOfSurjective _ _ |>.mpr
        (evenRestriction_eq_zero_of_mem R n hx)) _

/-- **The upper triangular subgroup of `SO(q_{2n})` on points**: a point of `SO(q_{2n})` lies in the
closed subgroup cut out by `evenHopfIdeal` exactly when its matrix is upper triangular. -/
@[simp↓]
theorem mem_quotientPointsSubgroup_evenHopfIdeal_iff {A : Type w} [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n)
        (evenHopfIdeal R n) (CommAlgCat.of R A) ↔
      (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) p) : GL (Fin (2 * n)) A) ∈ upperTriangularGroup (Fin (2 * n)) A := by
  rw [evenHopfIdeal_def, CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff,
    GeneralLinear.UpperTriangular.mem_definingPointsSubgroup_iff,
    ← pointsMulEquiv_mapPointsFunctor_evenRestriction]

end TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular

/-! ### The inclusion of `SO(q_{2n})` into `ker(det)` -/

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-- **Restriction of functions from `ker(det) ⊆ O(q_{2n})` to `SO(q_{2n})`**: the coordinate
morphism of the closed immersion of the kernel of the Dickson invariant into `ker(det)`. -/
noncomputable def splitEvenDetKernelRestriction :
    QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)) ⟶
      QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n :=
  CommHopfAlgCat.liftQuotient _ (SplitFormUpperTriangular.evenRestriction R n)
    fun _ hx ↦ SplitFormUpperTriangular.evenRestriction_eq_zero_of_mem R n hx

/-- Restricting functions from `GL_{2n}` to `ker(det)` and then to `SO(q_{2n})` is restricting them
to `SO(q_{2n})`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_splitEvenDetKernelRestriction :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R (2 * n))
        (QuadraticOrthogonal.detKernelHopfIdeal R (2 * n) (splitForm R (2 * n))) ≫
      splitEvenDetKernelRestriction R n = SplitFormUpperTriangular.evenRestriction R n :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- Restriction of functions from `ker(det) ⊆ O(q_{2n})` to `SO(q_{2n})` is surjective. -/
theorem splitEvenDetKernelRestriction_surjective :
    Function.Surjective (splitEvenDetKernelRestriction R n).hom :=
  CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _
    (SplitFormUpperTriangular.evenRestriction_surjective R n)

variable {R n} in
/-- A morphism `g` out of the coordinate algebra of `SO(q_{2n})` and a morphism `f` out of that of
`ker(det)` which agree on functions on `O(q_{2n})` agree on functions on `ker(det)`. -/
theorem splitEvenDetKernelRestriction_comp {K : CommHopfAlgCat.{u} R}
    {g : QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n ⟶ K}
    {f : QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)) ⟶ K}
    (h : CommHopfAlgCat.mkQuotient
        (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) ≫ g =
      CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) ≫ f) :
    splitEvenDetKernelRestriction R n ≫ g = f := by
  refine CommHopfAlgCat.mkQuotient_hom_ext ?_
  rw [mkQuotient_comp_splitEvenDetKernelRestriction_assoc,
    SplitFormUpperTriangular.evenRestriction_def, Category.assoc, h,
    CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc]

end TauCeti.AntidiagonalSpecialOrthogonal
