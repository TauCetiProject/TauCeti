/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Basic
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

* `TauCeti.SpecialLinear.centralizerHopfIdeal_centerCoordinateMap`: the subgroup `μₙ`, given by the
  coordinate map `TauCeti.SpecialLinear.centerCoordinateMap`, is central.
* `TauCeti.SpecialLinear.mem_weightSpace_centerCoordinateMap_iff` and
  `TauCeti.SpecialLinear.weightSpace_centerCoordinateMap_eq_top_iff`: a vector, or a whole
  representation, has degree `x` exactly when the scalar matrix of the universal root of unity acts
  on it by `x`.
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

open WithConv
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The subgroup `μₙ` of scalar matrices is central in `SLₙ`: its centralizer is `SLₙ`. -/
theorem centralizerHopfIdeal_centerCoordinateMap :
    (centerCoordinateMap R n).centralizerHopfIdeal = ⊥ := by
  rw [BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint, toConv_centerCoordinateMap]
  exact isCentralPoint_rootsOfUnityScalarPoints n _

section Universal

variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R (coordinateHopfAlgebra R n) V]

/-- **The scalar matrix of the universal root of unity detects the degree of a vector**: `v` has
degree `x` exactly when this matrix acts on it by `x`. -/
theorem mem_weightSpace_centerCoordinateMap_iff {x : Multiplicative (ZMod n)} {v : V} :
    v ∈ DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom x ↔
      Comodule.endOfPoint V (rootsOfUnityScalarPoints n
          (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (ZMod n)))))).ofConv (1 ⊗ₜ[R] v) =
        MonoidAlgebra.single x (1 : R) ⊗ₜ[R] v := by
  rw [DiagonalizableGroup.mem_weightSpace_iff_endOfPoint, ← toConv_centerCoordinateMap,
    ofConv_toConv]

/-- **A representation of `SLₙ` has degree `x` exactly when the scalar matrix of the universal root
of unity acts on it by `x`.** -/
theorem weightSpace_centerCoordinateMap_eq_top_iff {x : Multiplicative (ZMod n)} :
    DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom x = ⊤ ↔
      Comodule.endOfPoint V (rootsOfUnityScalarPoints n
          (toConv (AlgHom.id R (MonoidAlgebra R (Multiplicative (ZMod n)))))).ofConv =
        MonoidAlgebra.single x (1 : R) • LinearMap.id := by
  rw [DiagonalizableGroup.weightSpace_eq_top_iff_endOfPoint, ← toConv_centerCoordinateMap,
    ofConv_toConv]

end Universal

/-- The scalar matrix of a root of unity `ζ` acts on the vectors of degree `d` by `ζ ^ d`. -/
theorem endOfPoint_rootsOfUnityScalarPoints_tmul_of_mem_weightSpace {V : Type*} [AddCommMonoid V]
    [Module R V] [Comodule R (coordinateHopfAlgebra R n) V] {A : Type*} [CommRing A] [Algebra R A]
    (f : WithConv (MonoidAlgebra R (Multiplicative (ZMod n)) →ₐ[R] A)) (a : A) {d : ℕ} {v : V}
    (hv : v ∈ DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom
      (RootsOfUnityGroup.generator n ^ d)) :
    Comodule.endOfPoint V (rootsOfUnityScalarPoints n f).ofConv (a ⊗ₜ[R] v) =
      (a * ((RootsOfUnityGroup.pointsMulEquiv (R := R) (A := A) n f : Aˣ) : A) ^ d) ⊗ₜ v := by
  rw [← mapDomain_centerCoordinateMap, BialgHom.mapDomain_apply, ofConv_toConv]
  rw [DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace V (centerCoordinateMap R n)
    f.ofConv a hv, RootsOfUnityGroup.pointsMulEquiv_apply, ← map_pow f.ofConv,
    MonoidAlgebra.single_pow, one_pow]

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
      DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom x := by
  rw [centralCharacterSubcomodule, DiagonalizableGroup.weightSubcomodule_toSubmodule]

variable {V} in
/-- Membership in the part of degree `x` is membership in the weight space of `μₙ`. -/
@[simp]
theorem mem_centralCharacterSubcomodule {x : Multiplicative (ZMod n)} {v : V} :
    v ∈ centralCharacterSubcomodule R V x ↔
      v ∈ DiagonalizableGroup.weightSpace V (centerCoordinateMap R n).toCoalgHom x := by
  rw [centralCharacterSubcomodule, DiagonalizableGroup.mem_weightSubcomodule]

/-- **Every representation of `SLₙ` is the direct sum of the subrepresentations on which the central
subgroup `μₙ` acts by a character**, over every commutative ring. -/
theorem isInternal_centralCharacterSubcomodule :
    DirectSum.IsInternal fun x : Multiplicative (ZMod n) ↦
      (centralCharacterSubcomodule R V x).toSubmodule := by
  simp only [centralCharacterSubcomodule]
  exact DiagonalizableGroup.isInternal_weightSubcomodule

end Subcomodule

attribute [local instance] standardComodule in
/-- **The `d`-th tensor power of the standard representation of `SLₙ` has degree `d`** for the
grading by the characters `ℤ/n` of the centre. -/
theorem weightSpace_centerCoordinateMap_tensorPow (d : ℕ) :
    DiagonalizableGroup.weightSpace
      (tensorPow (FGComoduleCat.of (Fin n → R)) d :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n))
      (centerCoordinateMap R n).toCoalgHom (RootsOfUnityGroup.generator n ^ d) = ⊤ := by
  rw [weightSpace_centerCoordinateMap_eq_top_iff, ← one_pow d, ← MonoidAlgebra.single_pow]
  exact FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _
    (by rw [endOfPoint_rootsOfUnityScalarPoints, RootsOfUnityGroup.pointsMulEquiv_apply,
      ofConv_toConv, AlgHom.id_apply]) d

end TauCeti.SpecialLinear
