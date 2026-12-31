/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.GL2.Subgroups
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.DiagonalTorus

/-!
# Representability of the dynamic subgroups of `GL₂`

For the cocharacter `t ↦ diag(t, 1)`, the dynamic parabolic, Levi, and unipotent subgroup
functors are represented by the standard upper-triangular Borel, diagonal torus, and positive
root subgroup. This upgrades the pointwise calculations in
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.GL2.Subgroups` to natural isomorphisms of
group-valued functors.

Concretely, the three representing coordinate Hopf algebras are

* `UpperTriangular.coordinateHopfAlgebra R 2` for the dynamic parabolic;
* the rank-two split-torus group algebra for the dynamic Levi;
* `AdditiveGroup.coordinateHopfAlgebra R` for the dynamic unipotent subgroup.

The natural isomorphisms commute with the inclusions into `GL₂`: on every value algebra their
components are the existing Borel point equivalence, diagonal-torus point map, and positive
root-subgroup point map.

## Main declarations

* `TauCeti.GeneralLinear.Dynamic.GL2.borelPointsIsoParabolicFunctor` represents the dynamic
  parabolic functor by the Borel coordinate Hopf algebra.
* `TauCeti.GeneralLinear.Dynamic.GL2.splitTorusPointsIsoLeviFunctor` represents the dynamic
  Levi functor by the rank-two split torus.
* `TauCeti.GeneralLinear.Dynamic.GL2.additivePointsIsoUnipotentFunctor` represents the dynamic
  unipotent functor by the additive group.

## References

* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), §2.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear.Dynamic.GL2

universe u w

variable {R : Type u} [CommRing R]

/-- The Borel coordinate Hopf algebra represents the dynamic parabolic functor for
`t ↦ diag(t, 1)`. -/
noncomputable def borelPointsIsoParabolicFunctor :
    HopfAlgebra.pointsFunctor (R := R) (H := UpperTriangular.coordinateHopfAlgebra R 2) ≅
      Cocharacter.parabolicFunctor (dynamicCocharacter (R := R)) := by
  rw [dynamicCocharacter_eq_weightCocharacter]
  exact weightParabolicPointsIso R (UpperTriangular.weights 2)

/-- Transport of a points-functor isomorphism along an equality of cocharacters does not change
the ambient point underlying its components. -/
private theorem coe_eqToHom_hom_app_mpr
    {l l' : coordinateHopfAlgebra R 2 →ₐc[R] LaurentPolynomial R} (h : l' = l)
    (e : HopfAlgebra.pointsFunctor (R := R) (H := UpperTriangular.coordinateHopfAlgebra R 2) ≅
      Cocharacter.parabolicFunctor l)
    {A : Type w} [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := UpperTriangular.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    (((eqToHom (Cocharacter.parabolicFunctor_obj l' (CommAlgCat.of R A)))
      ((Eq.mpr (id (congrArg (fun a ↦ HopfAlgebra.pointsFunctor (R := R)
          (H := UpperTriangular.coordinateHopfAlgebra R 2) ≅ Cocharacter.parabolicFunctor a) h))
          e).hom.app (CommAlgCat.of R A) f) : Cocharacter.parabolic (CommAlgCat.of R A) l') :
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) (CommAlgCat.of R A)) =
      (((eqToHom (Cocharacter.parabolicFunctor_obj l (CommAlgCat.of R A)))
        (e.hom.app (CommAlgCat.of R A) f) : Cocharacter.parabolic (CommAlgCat.of R A) l) :
        HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) (CommAlgCat.of R A)) := by
  subst h
  rfl

/-- The ambient point underlying the represented dynamic-parabolic point is induced by the
quotient coordinate map. -/
theorem coe_borelPointsIsoParabolicFunctor_hom_app_apply
    {A : Type w} [CommRing A] [Algebra R A]
    (f : HopfAlgebra.points (R := R) (H := UpperTriangular.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    (((eqToHom (Cocharacter.parabolicFunctor_obj (dynamicCocharacter (R := R))
        (CommAlgCat.of R A)))
      ((borelPointsIsoParabolicFunctor (R := R)).hom.app (CommAlgCat.of R A) f) :
        Cocharacter.parabolic (CommAlgCat.of R A) (dynamicCocharacter (R := R))) :
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) (CommAlgCat.of R A)) =
      CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R 2)
        (weightParabolicDefiningHopfIdeal R (UpperTriangular.weights 2)) (CommAlgCat.of R A) f := by
  unfold borelPointsIsoParabolicFunctor
  rw [coe_eqToHom_hom_app_mpr dynamicCocharacter_eq_weightCocharacter]
  exact coe_weightParabolicPointsIso_hom_app_apply R (UpperTriangular.weights 2) f

/-! ## The dynamic Levi -/

/-- The rank-two split-torus coordinate Hopf algebra represents the dynamic Levi functor for
`t ↦ diag(t, 1)`: the general weight-Levi isomorphism for the injective weights
`UpperTriangular.weights 2`, read through the identification of the weight-Levi coordinate algebra
with the split-torus one. -/
noncomputable def splitTorusPointsIsoLeviFunctor :
    HopfAlgebra.pointsFunctor
        (R := R)
        (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) ≅
      Cocharacter.leviFunctor (dynamicCocharacter (R := R)) := by
  rw [dynamicCocharacter_eq_weightCocharacter]
  exact (CommHopfAlgCat.pointsFunctor (R := R)).mapIso
      (weightLeviDiagonalCoordinateIso R (UpperTriangular.weights 2)
        (UpperTriangular.weights_injective 2)).op ≪≫
    weightLeviPointsIso R (UpperTriangular.weights 2)

/-- The pointwise equivalence from the rank-two split torus to the dynamic Levi. -/
noncomputable def splitTorusLeviMulEquiv (A : CommAlgCat.{w} R) :
    HopfAlgebra.points
        (R := R)
        (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) A ≃*
      Cocharacter.levi A (dynamicCocharacter (R := R)) :=
  ((splitTorusPointsIsoLeviFunctor (R := R)).app A).groupIsoToMulEquiv

/-- The forward component of `splitTorusPointsIsoLeviFunctor` is the pointwise split-torus
equivalence. -/
@[simp]
theorem splitTorusPointsIsoLeviFunctor_hom_app_apply (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points
      (R := R)
      (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) A) :
    (splitTorusPointsIsoLeviFunctor (R := R)).hom.app A f =
      splitTorusLeviMulEquiv A f := by
  unfold splitTorusLeviMulEquiv
  rfl

/-- The inverse component of `splitTorusPointsIsoLeviFunctor` is the inverse pointwise
split-torus equivalence. -/
@[simp]
theorem splitTorusPointsIsoLeviFunctor_inv_app_apply (A : CommAlgCat.{w} R)
    (g : Cocharacter.levi A (dynamicCocharacter (R := R))) :
    (splitTorusPointsIsoLeviFunctor (R := R)).inv.app A g =
      (splitTorusLeviMulEquiv A).symm g := by
  unfold splitTorusLeviMulEquiv
  rfl

/-- Transport of a points-functor isomorphism along an equality of cocharacters does not change
the ambient point underlying its components. -/
private theorem coe_eqToHom_levi_hom_app_mpr
    {l l' : coordinateHopfAlgebra R 2 →ₐc[R] LaurentPolynomial R} (h : l' = l)
    (e : HopfAlgebra.pointsFunctor (R := R)
        (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) ≅
      Cocharacter.leviFunctor l)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R)
      (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) A) :
    (((eqToHom (Cocharacter.leviFunctor_obj l' A))
      ((Eq.mpr (id (congrArg (fun a ↦ HopfAlgebra.pointsFunctor (R := R)
          (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) ≅
            Cocharacter.leviFunctor a) h)) e).hom.app A f) : Cocharacter.levi A l') :
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) A) =
      (((eqToHom (Cocharacter.leviFunctor_obj l A)) (e.hom.app A f) : Cocharacter.levi A l) :
        HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) A) := by
  subst h
  rfl

/-- The ambient point underlying the represented dynamic-Levi point of a split-torus point is its
diagonal-torus point. -/
@[simp]
theorem coe_splitTorusLeviMulEquiv_apply (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points
      (R := R)
      (H := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ))) A) :
    ((splitTorusLeviMulEquiv A f :
        Cocharacter.levi A (dynamicCocharacter (R := R))) :
      WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A)) =
      diagonalTorusPoints f := by
  -- The group equivalence `splitTorusLeviMulEquiv` is the component at `A` of the functor
  -- isomorphism `splitTorusPointsIsoLeviFunctor`, whose codomain is
  -- `(Cocharacter.leviFunctor l).obj A`, only propositionally equal to `Cocharacter.levi A l`
  -- (`Cocharacter.leviFunctor_obj`). The `change` exposes this identification as `eqToHom`
  -- applied to the component; both sides are definitionally the same ambient point, because
  -- `groupIsoToMulEquiv` and `eqToHom` on these subgroup-valued objects are transparent. Then
  -- `coe_eqToHom_levi_hom_app_mpr` moves the transport across the cocharacter equality.
  change (((eqToHom (Cocharacter.leviFunctor_obj (dynamicCocharacter (R := R)) A))
      ((splitTorusPointsIsoLeviFunctor (R := R)).hom.app A f) :
      Cocharacter.levi A (dynamicCocharacter (R := R))) :
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) A) = _
  unfold splitTorusPointsIsoLeviFunctor
  rw [coe_eqToHom_levi_hom_app_mpr dynamicCocharacter_eq_weightCocharacter]
  -- The composite isomorphism acts componentwise: first the coordinate identification, then the
  -- general weight-Levi representing isomorphism.
  change (((eqToHom
      (Cocharacter.leviFunctor_obj (weightCocharacter (R := R) (UpperTriangular.weights 2)) A))
      ((weightLeviPointsIso R (UpperTriangular.weights 2)).hom.app A
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (weightLeviDiagonalCoordinateIso R (UpperTriangular.weights 2)
            (UpperTriangular.weights_injective 2)).hom).app A f)) :
      Cocharacter.levi A (weightCocharacter (R := R) (UpperTriangular.weights 2))) :
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 2) A) = _
  refine (coe_weightLeviPointsIso_hom_app_apply R (UpperTriangular.weights 2) (A := A) _).trans ?_
  rw [← mapPointsFunctor_diagonalTorusCoordinateMap_app,
    ← mkQuotient_comp_weightLeviDiagonalCoordinateMap R (UpperTriangular.weights 2),
    ← weightLeviDiagonalCoordinateIso_hom R _ (UpperTriangular.weights_injective 2),
    CommHopfAlgCat.Hom.mapPointsFunctor_comp, NatTrans.comp_app]
  rfl

/-- The diagonal-torus point of the image of a dynamic-Levi point under the inverse of
`splitTorusLeviMulEquiv` is the underlying ambient point. -/
@[simp]
theorem diagonalTorusPoints_splitTorusLeviMulEquiv_symm (A : CommAlgCat.{w} R)
    (g : Cocharacter.levi A (dynamicCocharacter (R := R))) :
    diagonalTorusPoints ((splitTorusLeviMulEquiv A).symm g) =
      (g : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A)) := by
  rw [← coe_splitTorusLeviMulEquiv_apply]
  exact congrArg Subtype.val ((splitTorusLeviMulEquiv A).apply_symm_apply g)

/-! ## The dynamic unipotent subgroup -/

/-- The positive root-subgroup point map, with codomain restricted to the dynamic unipotent
subgroup. -/
private noncomputable def additiveToUnipotent (A : CommAlgCat.{w} R) :
    HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A →*
      Cocharacter.unipotent A (dynamicCocharacter (R := R)) :=
  (rootSubgroupPoints (R := R) (N := 2) (A := A)
    (by decide : (0 : Fin 2) ≠ 1)).codRestrict _ fun f ↦
      (mem_dynamicUnipotent_iff_exists_rootSubgroupPoint
        (R := R) (A := A) (rootSubgroupPoints (by decide) f)).mpr ⟨f, rfl⟩

/-- The pointwise equivalence from the additive group to the dynamic unipotent subgroup. -/
noncomputable def additiveUnipotentMulEquiv (A : CommAlgCat.{w} R) :
    HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A ≃*
      Cocharacter.unipotent A (dynamicCocharacter (R := R)) :=
  MulEquiv.ofBijective (additiveToUnipotent A) ⟨
    fun _ _ h ↦ rootSubgroupPoints_injective (by decide) (congrArg Subtype.val h),
    fun g ↦ by
      obtain ⟨f, hf⟩ :=
        (mem_dynamicUnipotent_iff_exists_rootSubgroupPoint (R := R) (A := A) g).mp g.property
      exact ⟨f, Subtype.ext hf⟩⟩

@[simp]
theorem coe_additiveUnipotentMulEquiv_apply (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    ((additiveUnipotentMulEquiv A f :
        Cocharacter.unipotent A (dynamicCocharacter (R := R))) :
      WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A)) =
      rootSubgroupPoints (by decide : (0 : Fin 2) ≠ 1) f := by
  unfold additiveUnipotentMulEquiv additiveToUnipotent
  rfl

/-- The positive root-subgroup point of the image of a dynamic unipotent point under the inverse of
`additiveUnipotentMulEquiv` is the underlying ambient point. -/
@[simp]
theorem rootSubgroupPoints_additiveUnipotentMulEquiv_symm (A : CommAlgCat.{w} R)
    (g : Cocharacter.unipotent A (dynamicCocharacter (R := R))) :
    rootSubgroupPoints (by decide : (0 : Fin 2) ≠ 1) ((additiveUnipotentMulEquiv A).symm g) =
      (g : WithConv (coordinateHopfAlgebra R 2 →ₐ[R] A)) := by
  rw [← coe_additiveUnipotentMulEquiv_apply]
  exact congrArg Subtype.val ((additiveUnipotentMulEquiv A).apply_symm_apply g)

/-- The additive-group coordinate Hopf algebra represents the dynamic unipotent functor for
`t ↦ diag(t, 1)`. -/
noncomputable def additivePointsIsoUnipotentFunctor :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ≅
      Cocharacter.unipotentFunctor (dynamicCocharacter (R := R)) :=
  NatIso.ofComponents
    (fun A ↦ (additiveUnipotentMulEquiv A).toGrpIso)
    (by
      intro A B φ
      rw [Cocharacter.unipotentFunctor_map]
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro (f : HopfAlgebra.points
        (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A)
      apply Subtype.ext
      -- Both component maps are restrictions of the corresponding ambient point maps.
      unfold HopfAlgebra.pointsFunctor
      change ((additiveUnipotentMulEquiv B
          (HopfAlgebra.mapPoints (H := AdditiveGroup.coordinateHopfAlgebra R) φ f) :
            Cocharacter.unipotent B (dynamicCocharacter (R := R))) :
          WithConv (coordinateHopfAlgebra R 2 →ₐ[R] B)) =
        ((Cocharacter.mapUnipotent (dynamicCocharacter (R := R)) φ
            (additiveUnipotentMulEquiv A f) :
              Cocharacter.unipotent B (dynamicCocharacter (R := R))) :
            WithConv (coordinateHopfAlgebra R 2 →ₐ[R] B))
      rw [coe_additiveUnipotentMulEquiv_apply, Cocharacter.coe_mapUnipotent_apply,
        coe_additiveUnipotentMulEquiv_apply]
      exact (mapValue_rootSubgroupPoints φ.hom (by decide) f).symm)

/-- The forward component of `additivePointsIsoUnipotentFunctor` is the pointwise additive
equivalence. -/
@[simp]
theorem additivePointsIsoUnipotentFunctor_hom_app_apply (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (additivePointsIsoUnipotentFunctor (R := R)).hom.app A f =
      additiveUnipotentMulEquiv A f := by
  unfold additivePointsIsoUnipotentFunctor
  rfl

/-- The inverse component of `additivePointsIsoUnipotentFunctor` is the inverse pointwise
additive equivalence. -/
@[simp]
theorem additivePointsIsoUnipotentFunctor_inv_app_apply (A : CommAlgCat.{w} R)
    (g : Cocharacter.unipotent A (dynamicCocharacter (R := R))) :
    (additivePointsIsoUnipotentFunctor (R := R)).inv.app A g =
      (additiveUnipotentMulEquiv A).symm g := by
  unfold additivePointsIsoUnipotentFunctor
  rfl

end TauCeti.GeneralLinear.Dynamic.GL2
