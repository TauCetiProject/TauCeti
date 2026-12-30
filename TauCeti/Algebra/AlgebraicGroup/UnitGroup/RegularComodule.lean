/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group
public import TauCeti.Algebra.Coalgebra.Comodule.Yoneda
import Mathlib.Algebra.Ring.Ext
import TauCeti.RingTheory.TensorProduct.MulRight

/-!
# The left regular representation of the unit group of an algebra

Let `A` be an associative algebra, finite and free over a commutative ring `R`, and let `GL₁(A)` be
its affine group of units, with points `(A ⊗[R] S)ˣ`. It acts linearly on `A` by left
multiplication. This file constructs the corresponding comodule
`TauCeti.UnitGroup.regularComodule` over the coordinate Hopf algebra of `GL₁(A)`.

Right multiplications by elements of `A` commute with the action, so they are endomorphisms of this
representation (`TauCeti.UnitGroup.mulRightHom`). The representation is faithful
(`TauCeti.UnitGroup.isFaithful_regularComodule`): its matrix coefficients are the coordinates of the
universal unit, which generate the coordinate algebra together with their antipodes.

## Main declarations

* `TauCeti.UnitGroup.regularComodule`: the left regular representation of `GL₁(A)` on `A`.
* `TauCeti.UnitGroup.coact_regularComodule`, `TauCeti.UnitGroup.coact_regularComodule_eq_sum`: its
  coaction, in terms of the universal unit and in coordinates.
* `TauCeti.UnitGroup.endOfPoint_regularComodule`: a point acts by left multiplication by the
  corresponding unit.
* `TauCeti.UnitGroup.mulRightHom`: right multiplication as an endomorphism of the representation.
* `TauCeti.UnitGroup.isFaithful_regularComodule`: the left regular representation is faithful.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§4.a and 4.d.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.UnitGroup

universe u

variable (R A : Type u) [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]

/-- The coordinate Hopf algebra of the unit group of `A`. -/
local notation "𝒪" => coordinateHopfAlgebra R A

/-- The action of the points of the unit group on `S ⊗[R] A` by left multiplication. -/
private noncomputable def leftMulAction (S : Type u) [CommSemiring S] [Algebra R S] :
    WithConv (𝒪 →ₐ[R] S) →* Module.End S (S ⊗[R] A) :=
  let : CommRing S := (algebraMap R S).commSemiringToCommRing
  (Algebra.lmul S (S ⊗[R] A) : S ⊗[R] A →* Module.End S (S ⊗[R] A)).comp <|
    ((Algebra.TensorProduct.comm R A S : A ⊗[R] S →* S ⊗[R] A).comp (Units.coeHom _)).comp
      (pointsMulEquiv R A S).toMonoidHom

variable {R A} in
private theorem leftMulAction_apply (S : Type u) [CommRing S] [Algebra R S]
    (g : WithConv (𝒪 →ₐ[R] S)) (x : S ⊗[R] A) :
    leftMulAction R A S g x =
      Algebra.TensorProduct.comm R A S (pointsMulEquiv R A S g : A ⊗[R] S) * x := by
  simp only [leftMulAction, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Units.coeHom_apply]
  rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  -- `leftMulAction` rebuilds the ring structure of `S` from its semiring structure. The result
  -- agrees with the given `CommRing S`, because both have the same addition and multiplication.
  -- This equality is the only goal that `congr!` leaves.
  congr! 5
  exact CommRing.ext rfl rfl

private theorem rTensor_leftMulAction (S T : Type u) [CommSemiring S] [Algebra R S]
    [CommSemiring T] [Algebra R T] (φ : S →ₐ[R] T) (g : WithConv (𝒪 →ₐ[R] S)) (x : S ⊗[R] A) :
    LinearMap.rTensor A φ.toLinearMap (leftMulAction R A S g x) =
      leftMulAction R A T (AlgHom.mapValue φ g) (LinearMap.rTensor A φ.toLinearMap x) := by
  let : CommRing S := (algebraMap R S).commSemiringToCommRing
  let : CommRing T := (algebraMap R T).commSemiringToCommRing
  rw [leftMulAction_apply, leftMulAction_apply, AlgHom.rTensor_toLinearMap_apply,
    AlgHom.rTensor_toLinearMap_apply, map_mul, ← Algebra.TensorProduct.comm_comp_map_apply,
    pointsMulEquiv_mapValue, Units.coe_map, MonoidHom.coe_ofClass]

/-- **The left regular representation of the unit group.** The affine group of units of `A` acts on
the module `A` by left multiplication: a point with values in `S`, that is, a unit of `A ⊗[R] S`,
multiplies `S ⊗[R] A` on the left (`TauCeti.UnitGroup.endOfPoint_regularComodule`). -/
@[instance_reducible]
noncomputable def regularComodule : Comodule R 𝒪 A :=
  Comodule.ofNaturality (rTensor_leftMulAction R A)

attribute [local instance] regularComodule

variable {R A}

/-- The coaction of the left regular representation is left multiplication by the universal unit. -/
theorem coact_regularComodule (a : A) :
    Comodule.coact (R := R) (C := 𝒪) a =
      (pointsMulEquiv R A 𝒪 (toConv (AlgHom.id R 𝒪)) : A ⊗[R] 𝒪) * (a ⊗ₜ[R] 1) := by
  refine (Comodule.coact_ofNaturality_apply (rTensor_leftMulAction R A) a).trans ?_
  rw [leftMulAction_apply]
  refine ((Algebra.TensorProduct.comm R A 𝒪).symm_apply_eq.mpr ?_)
  simp

/-- The coaction of the left regular representation in the coordinates of a basis. -/
theorem coact_regularComodule_eq_sum {ι : Type u} [Fintype ι] (b : Module.Basis ι R A) (a : A) :
    Comodule.coact (R := R) (C := 𝒪) a = ∑ i, (b i * a) ⊗ₜ[R]
      (coordinateHopfAlgebraAlgEquiv b).symm
        (algebraMap (MvPolynomial ι R) (CoordinateRing b) (MvPolynomial.X i)) := by
  rw [coact_regularComodule, coe_pointsMulEquiv b, Finset.sum_mul]
  simp

/-- The coaction of the left regular representation commutes with right multiplication. -/
theorem coact_regularComodule_mul (a b : A) :
    Comodule.coact (R := R) (C := 𝒪) (a * b) =
      Comodule.coact (R := R) (C := 𝒪) a * (b ⊗ₜ[R] 1) := by
  simp [coact_regularComodule, mul_assoc]

/-- A point of the unit group acts in the left regular representation by left multiplication by
the corresponding unit. -/
theorem endOfPoint_regularComodule {S : Type u} [CommRing S] [Algebra R S] (g : 𝒪 →ₐ[R] S)
    (x : S ⊗[R] A) :
    Comodule.endOfPoint A g x =
      Algebra.TensorProduct.comm R A S (pointsMulEquiv R A S (toConv g) : A ⊗[R] S) * x :=
  (LinearMap.congr_fun (Comodule.endOfPoint_ofNaturality (rTensor_leftMulAction R A) S (toConv g))
    x).trans (leftMulAction_apply S _ x)

variable (R) in
/-- Right multiplication by an element of `A` is an endomorphism of the left regular
representation of the unit group. -/
noncomputable def mulRightHom (b : A) : Comodule.Hom R 𝒪 A A where
  toLinearMap := LinearMap.mulRight R b
  map_coact := by
    ext a
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, coact_regularComodule_mul]
    rw [← LinearMap.rTensor_def, LinearMap.rTensor_mulRight_apply]

@[simp]
theorem mulRightHom_toLinearMap (b : A) :
    (mulRightHom R b).toLinearMap = LinearMap.mulRight R b :=
  (rfl)

@[simp]
theorem mulRightHom_apply (b a : A) : mulRightHom R b a = a * b := by
  rw [← Comodule.Hom.coe_toLinearMap, mulRightHom_toLinearMap, LinearMap.mulRight_apply]

variable (R A) in
/-- **The left regular representation of the unit group is faithful.** -/
theorem isFaithful_regularComodule : Comodule.IsFaithful (k := R) (H := 𝒪) (V := A) := by
  let b := Module.Free.chooseBasis R A
  refine (Comodule.isFaithful_iff_matrixCoefficientSubalgebra_sup_antipode_eq_top
    (b.reindex (Fintype.equivFin _))).mpr ?_
  -- The coordinates are the matrix coefficients of `1`.
  have h i : (coordinateHopfAlgebraAlgEquiv b).symm
      (algebraMap (MvPolynomial (Module.Free.ChooseBasisIndex R A) R) (CoordinateRing b)
        (MvPolynomial.X i)) ∈
        Comodule.matrixCoefficientSubalgebra (R := R) (C := 𝒪) (M := A) := by
    have h := Comodule.matrixCoefficient_mem_subalgebra (R := R) (C := 𝒪) (b.coord i) (1 : A)
    rw [Comodule.matrixCoefficient_def, coact_regularComodule_eq_sum b] at h
    simpa [Finsupp.single_apply] using h
  rw [eq_top_iff, ← adjoin_coordinate_union_antipode_eq_top b, Algebra.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Algebra.mem_sup_left (h i)
  · exact Algebra.mem_sup_right (Subalgebra.mem_map.mpr ⟨_, h i, rfl⟩)

end TauCeti.UnitGroup
