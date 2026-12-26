/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.TensorPower
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarPoint

/-!
# The grading of the representations of `SLₙ` by the characters of the centre

The scalar matrices in `SLₙ` form a central subgroup `μₙ`, over every commutative ring `R`. So
every representation `V` of `SLₙ` is the direct sum of subrepresentations `V_x`, for `x` in the
character group `ℤ/n` of `μₙ`: the scalar matrix of a root of unity `ζ` acts on `V_x` by `ζ ^ d` if
`x` is the class of `d`. Morphisms of representations preserve this grading
(`TauCeti.DiagonalizableGroup.map_mem_weightSpace`) and degrees add on tensor products
(`TauCeti.DiagonalizableGroup.tmul_mem_weightSpace_tensor`). The `d`-th tensor power of the standard
representation has degree `d`.

For `n = 2` this is the decomposition of a representation of `SL₂` into its even and its odd part.
It does not need that `2` is invertible in `R`.

## Main declarations

* `TauCeti.SpecialLinear.centerCoordinateMap`: the coordinate map `O(SLₙ) → R[ℤ/n]` of the subgroup
  `μₙ` of scalar matrices.
* `TauCeti.SpecialLinear.mapDomain_centerCoordinateMap`: on points it is
  `TauCeti.SpecialLinear.rootsOfUnityScalarPoints`.
* `TauCeti.SpecialLinear.centralCharacterSubcomodule`: the part of a representation on which the
  centre acts by a given character.
* `TauCeti.SpecialLinear.isInternal_centralCharacterSubcomodule`: a representation is the direct sum
  of these parts.
* `TauCeti.SpecialLinear.weightSpace_centerCoordinateMap_tensorPow`: the degree of the tensor powers
  of the standard representation.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u w

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The scalar matrices of roots of unity, as a natural map of group-valued points. -/
private noncomputable def rootsOfUnityScalarPointsMap :
    HopfAlgebra.pointsFunctor (R := R) (H := MonoidAlgebra R (Multiplicative (ZMod n))) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n) where
  app A := GrpCat.ofHom (rootsOfUnityScalarPoints (A := A) n)
  naturality _ _ φ := by
    ext q
    exact (mapValue_rootsOfUnityScalarPoints n φ.hom q).symm

/-- **The coordinate map `O(SLₙ) → R[ℤ/n]` of the central subgroup `μₙ`** of scalar matrices. -/
noncomputable def centerCoordinateMap :
    coordinateHopfAlgebra R n →ₐc[R] MonoidAlgebra R (Multiplicative (ZMod n)) :=
  (CommHopfAlgCat.homOfPointsMap (H := .of R (MonoidAlgebra R (Multiplicative (ZMod n))))
    (rootsOfUnityScalarPointsMap.{u, u} R n)).hom

variable {R n}

-- Not `@[simp]`: `BialgHom.mapDomain_apply` rewrites the left-hand side.
/-- On points, `centerCoordinateMap` sends a root of unity to its scalar matrix. -/
theorem mapDomain_centerCoordinateMap {A : Type w} [CommRing A] [Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) :
    BialgHom.mapDomain (centerCoordinateMap R n) f = rootsOfUnityScalarPoints n f := by
  refine (CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app
    (H := .of R (MonoidAlgebra R (Multiplicative (ZMod n))))
    (rootsOfUnityScalarPointsMap.{u, u} R n) (CommAlgCat.of R A) f).trans ?_
  refine (mapValue_rootsOfUnityScalarPoints n f.ofConv _).trans ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- The point of `SLₙ` given by `centerCoordinateMap` is the scalar matrix of the universal root of
unity. -/
theorem toConv_centerCoordinateMap :
    toConv (centerCoordinateMap R n).toAlgHom = rootsOfUnityScalarPoints n
      (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (ZMod n))))) := by
  rw [← mapDomain_centerCoordinateMap, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.id_comp]

/-- The subgroup `μₙ` of scalar matrices is central in `SLₙ`: its centralizer is `SLₙ`. -/
theorem centralizerHopfIdeal_centerCoordinateMap :
    (centerCoordinateMap R n).centralizerHopfIdeal = ⊥ := by
  rw [BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint, toConv_centerCoordinateMap]
  exact isCentralPoint_rootsOfUnityScalarPoints n _

/-- The scalar matrix of a root of unity `ζ` acts on the vectors of degree `d` by `ζ ^ d`. -/
theorem endOfPoint_rootsOfUnityScalarPoints_tmul_of_mem_weightSpace {V : Type*} [AddCommMonoid V]
    [Module R V] [Comodule R (coordinateHopfAlgebra R n) V] {A : Type*} [CommRing A] [Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) (a : A) {d : ℕ} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom
      (RootsOfUnityGroup.generator n ^ d)) :
    Comodule.endOfPoint V (rootsOfUnityScalarPoints n f).ofConv (a ⊗ₜ[R] v) =
      (a * ((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n f : Aˣ) : A) ^ d) ⊗ₜ v := by
  rw [← mapDomain_centerCoordinateMap, BialgHom.mapDomain_apply, ofConv_toConv]
  refine (DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace V (centerCoordinateMap R n)
    f.ofConv a hv).trans ?_
  rw [RootsOfUnityGroup.pointsMulEquiv_apply, ← map_pow f.ofConv, MonoidAlgebra.single_pow, one_pow]

section Subcomodule

variable (V : Type*) [AddCommGroup V] [Module R V] [Comodule R (coordinateHopfAlgebra R n) V]

variable (R) in
/-- The part of a representation `V` of `SLₙ` on which the central subgroup `μₙ` acts by the
character `x`, as a subrepresentation. For `n = 2` these are the even and the odd part of `V`. -/
noncomputable def centralCharacterSubcomodule (x : Multiplicative (ZMod n)) :
    Subcomodule R (coordinateHopfAlgebra R n) V :=
  DiagonalizableGroup.weightSubcomodule V (centerCoordinateMap R n).toCoalgHom
    (BialgHom.map_comul_eq_comm_map_comul_of_centralizerHopfIdeal_eq_bot _
      centralizerHopfIdeal_centerCoordinateMap) x

/-- The underlying submodule is the weight space of the subgroup `μₙ`. -/
@[simp]
theorem centralCharacterSubcomodule_toSubmodule (x : Multiplicative (ZMod n)) :
    (centralCharacterSubcomodule R V x).toSubmodule =
      DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom x :=
  DiagonalizableGroup.weightSubcomodule_toSubmodule x

variable {V} in
/-- Membership in the part of degree `x` is membership in the weight space of `μₙ`. -/
@[simp]
theorem mem_centralCharacterSubcomodule {x : Multiplicative (ZMod n)} {v : V} :
    v ∈ centralCharacterSubcomodule R V x ↔
      v ∈ DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom x :=
  DiagonalizableGroup.mem_weightSubcomodule

/-- **Every representation of `SLₙ` is the direct sum of the subrepresentations on which the central
subgroup `μₙ` acts by a character**, over every commutative ring. -/
theorem isInternal_centralCharacterSubcomodule :
    DirectSum.IsInternal fun x : Multiplicative (ZMod n) ↦
      (centralCharacterSubcomodule R V x).toSubmodule := by
  rw [funext (centralCharacterSubcomodule_toSubmodule (R := R) V)]
  -- The two sides differ in the decidability instance of the index type.
  convert DiagonalizableGroup.isInternal_weightSpace V (centerCoordinateMap R n).toCoalgHom

end Subcomodule

/-- If the scalar matrix of every root of unity `ζ` acts on a representation by `ζ ^ d`, then the
representation has degree `d`. It is enough to test the universal root of unity. -/
theorem weightSpace_centerCoordinateMap_eq_top {V : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R (coordinateHopfAlgebra R n) V] {d : ℕ}
    (hV : Comodule.endOfPoint V (rootsOfUnityScalarPoints n
        (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (ZMod n)))))).ofConv =
      MonoidAlgebra.single (RootsOfUnityGroup.generator n) (1 : R) ^ d • LinearMap.id) :
    DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom
      (RootsOfUnityGroup.generator n ^ d) = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  rw [DiagonalizableGroup.mem_weightSpace_iff_endOfPoint,
    ← ofConv_toConv (centerCoordinateMap R n).toAlgHom, toConv_centerCoordinateMap, hV,
    LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    MonoidAlgebra.single_pow, one_pow]

attribute [local instance] standardComodule in
/-- **The `d`-th tensor power of the standard representation of `SLₙ` has degree `d`** for the
grading by the characters `ℤ/n` of the centre. -/
theorem weightSpace_centerCoordinateMap_tensorPow (d : ℕ) :
    DiagonalizableGroup.weightSpace
      (tensorPow (FGComoduleCat.of (Fin n → R)) d :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n))
      (centerCoordinateMap R n).toCoalgHom (RootsOfUnityGroup.generator n ^ d) = ⊤ :=
  weightSpace_centerCoordinateMap_eq_top <| FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _
    (by rw [endOfPoint_rootsOfUnityScalarPoints, RootsOfUnityGroup.pointsMulEquiv_apply,
      ofConv_toConv, AlgHom.id_apply]) d

end TauCeti.SpecialLinear
