/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Center
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TensorPowDet
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarPoint

/-!
# Scalar matrices on the representations `V^⊗m ⊗ det ^ a` of `GLₙ`

Let `V` be the standard representation of `GLₙ` over a commutative ring `R`. The scalar matrix of a
unit `t` acts on `V^⊗m ⊗ det ^ a` by `t ^ (m + n * a)`. For the universal unit `T` of `R[T;T⁻¹]`
this shows that there are no nonzero morphisms from `V^⊗m ⊗ det ^ a` to `V^⊗l ⊗ det ^ b` unless
`m + n * a = l + n * b`. This holds over every commutative ring, since the powers of `T` are
linearly independent over it.

## Main declarations

* `TauCeti.GeneralLinear.endOfPoint_eq_smul_id`: a point with scalar matrix acts on the standard
  representation by this scalar.
* `TauCeti.GeneralLinear.endOfPoint_tensorPowDet_scalarTorusPoints`: the action of the scalar
  matrices on `V^⊗m ⊗ det ^ a`.
* `TauCeti.GeneralLinear.hom_eq_zero_of_endOfPoint_scalarTorusPoints`: the vanishing of morphisms
  between representations on which the scalar matrices act by different powers.
* `TauCeti.GeneralLinear.tensorPowDet_hom_eq_zero`: the case of the representations
  `V^⊗m ⊗ det ^ a`.
* `TauCeti.GeneralLinear.standard_tensor_hom_unit_eq_zero`: `V` has no nonzero invariant bilinear
  form.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} {A : Type w} [CommRing A] [Algebra R A]

section Points

attribute [local instance] standardComodule

/-- A point of `GLₙ` whose matrix is the scalar matrix `c` acts on the standard comodule by `c`. -/
theorem endOfPoint_eq_smul_id {g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)} {c : A}
    (hg : (pointsMulEquiv (R := R) (A := A) n g : Matrix (Fin n) (Fin n) A) =
      Matrix.scalar (Fin n) c) :
    Comodule.endOfPoint (Fin n → R) g.ofConv = c • LinearMap.id := by
  have hc : (Matrix.scalar (Fin n) c).mulVecLin = c • LinearMap.id :=
    LinearMap.ext fun v ↦ funext fun i ↦ by simp [Matrix.mulVec_diagonal]
  have h := piScalarRight_comp_endOfPoint R n g
  rw [Matrix.GeneralLinearGroup.coe_toLin, ← pointsMulEquiv_apply, hg, hc] at h
  refine (LinearMap.cancel_left (LinearEquiv.injective
    (TensorProduct.piScalarRight R A A (Fin n)))).mp ?_
  simpa only [LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul, LinearMap.comp_id]
    using h

/-- The scalar matrix of a unit acts on the standard comodule by this unit. -/
theorem endOfPoint_scalarTorusPoints (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    Comodule.endOfPoint (Fin n → R) (scalarTorusPoints n f).ofConv =
      (MultiplicativeGroup.pointsMulEquiv f : A) • LinearMap.id :=
  endOfPoint_eq_smul_id <| by
    rw [pointsMulEquiv_scalarTorusPoints, Matrix.GeneralLinearGroup.coe_scalar]

end Points

/-- The determinant of the scalar matrix of a unit is the `n`-th power of the unit. -/
@[simp]
theorem characterValue_determinantGroupLike_scalarTorusPoints
    (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    (determinantGroupLike R n).characterValue A (scalarTorusPoints n f) =
      MultiplicativeGroup.pointsMulEquiv f ^ n := by
  refine Units.ext ?_
  rw [GroupLike.val_characterValue, point_apply_determinantGroupLike,
    pointToGeneralLinear_scalarTorusPoints, ← Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]

/-- **The scalar matrix of a unit `t` acts on `V^⊗m ⊗ det ^ a`** by `t ^ (m + n * a)`. -/
theorem endOfPoint_tensorPowDet_scalarTorusPoints (p : ℕ × ℤ)
    (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    Comodule.endOfPoint (tensorPowDet R n p) (scalarTorusPoints n f).ofConv =
      ((MultiplicativeGroup.pointsMulEquiv f ^ (p.1 + n * p.2 : ℤ) : Aˣ) : A) •
        LinearMap.id := by
  have hline : Comodule.endOfPoint (determinantGroupLike R n ^ p.2).line
      (scalarTorusPoints n f).ofConv =
        ((MultiplicativeGroup.pointsMulEquiv f ^ (n * p.2 : ℤ) : Aˣ) : A) • LinearMap.id := by
    rw [zpow_mul, zpow_natCast, ← characterValue_determinantGroupLike_scalarTorusPoints,
      ← GroupLike.characterValue_zpow, GroupLike.val_characterValue]
    -- The line of a group-like element is the comodule `Comodule.groupLike` on `R`.
    exact Comodule.endOfPoint_groupLike (V := R) _ _
  rw [tensorPowDet_def, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  -- The tensor product of two objects is the tensor product of comodules.
  exact Comodule.endOfPoint_tensor_eq_smul_id
    (FGComoduleCat.endOfPoint_tensorPow_eq_smul_id _ (endOfPoint_scalarTorusPoints f) p.1) hline

/-- The value of the universal point of the multiplicative group is the unit `T`. -/
private theorem val_pointsMulEquiv_id_zpow (k : ℤ) :
    ((MultiplicativeGroup.pointsMulEquiv (toConv (AlgHom.id R R[T;T⁻¹])) ^ k : R[T;T⁻¹]ˣ) :
      R[T;T⁻¹]) = LaurentPolynomial.T k := by
  rw [← MultiplicativeGroup.characterValue_groupLikeT, ← GroupLike.characterValue_zpow,
    GroupLike.val_characterValue, ofConv_toConv, AlgHom.id_apply]
  exact MultiplicativeGroup.groupLikeT_zpow_val R k

/-- Let the scalar matrices act on representations `M` and `N` of `GLₙ` by the `k`-th and the `l`-th
power, which can be tested on the universal unit `T`. **If `k ≠ l`, then every morphism from `M` to
`N` is zero.** -/
theorem hom_eq_zero_of_endOfPoint_scalarTorusPoints
    {M N : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)} {k l : ℤ}
    (hM : Comodule.endOfPoint M (scalarTorusPoints n (toConv (AlgHom.id R R[T;T⁻¹]))).ofConv =
      (LaurentPolynomial.T k : R[T;T⁻¹]) • LinearMap.id)
    (hN : Comodule.endOfPoint N (scalarTorusPoints n (toConv (AlgHom.id R R[T;T⁻¹]))).ofConv =
      (LaurentPolynomial.T l : R[T;T⁻¹]) • LinearMap.id)
    (h : k ≠ l) (f : M ⟶ N) : f = 0 := by
  refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  -- Compare the coefficients at the `k`-th power of `T`.
  have hc := congrArg (fun t ↦ TensorProduct.lid R _
    (((FunLike.evalLinearMap R (ℤ →₀ R) k).comp
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap).rTensor _ t))
      (f.hom.tmul_apply_eq_tmul_apply hM hN v)
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, AddMonoidAlgebra.coeffLinearEquiv_apply,
    FunLike.evalLinearMap_apply, LaurentPolynomial.T_apply, ite_true, ite_eq_right h, one_smul,
    zero_smul] at hc
  rw [FGComoduleCat.zero_apply]
  exact hc

/-- **Morphisms from `V^⊗m ⊗ det ^ a` to `V^⊗l ⊗ det ^ b` vanish** unless `m + n * a = l + n * b`,
for the standard representation `V` of `GLₙ`. -/
theorem tensorPowDet_hom_eq_zero {p q : ℕ × ℤ} (h : (p.1 + n * p.2 : ℤ) ≠ q.1 + n * q.2)
    (f : tensorPowDet R n p ⟶ tensorPowDet R n q) : f = 0 :=
  hom_eq_zero_of_endOfPoint_scalarTorusPoints
    (by rw [endOfPoint_tensorPowDet_scalarTorusPoints, val_pointsMulEquiv_id_zpow])
    (by rw [endOfPoint_tensorPowDet_scalarTorusPoints, val_pointsMulEquiv_id_zpow]) h f

section Standard

attribute [local instance] standardComodule

/-- **The standard representation of `GLₙ` has no nonzero invariant bilinear form.** For `n = 2`
this is the difference from `SL₂`, where the determinant is such a form. -/
theorem standard_tensor_hom_unit_eq_zero
    (f : (FGComoduleCat.of (Fin n → R) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) ⊗
      FGComoduleCat.of (Fin n → R) ⟶ 𝟙_ _) : f = 0 := by
  have hV := endOfPoint_scalarTorusPoints (R := R) (n := n) (toConv (AlgHom.id R R[T;T⁻¹]))
  rw [← zpow_one (MultiplicativeGroup.pointsMulEquiv _), val_pointsMulEquiv_id_zpow] at hV
  refine hom_eq_zero_of_endOfPoint_scalarTorusPoints (k := 1 + 1) (l := 0) ?_ ?_ (by decide) f
  · rw [LaurentPolynomial.T_add]
    -- The tensor product of two objects is the tensor product of comodules.
    exact Comodule.endOfPoint_tensor_eq_smul_id hV hV
  · rw [LaurentPolynomial.T_zero, one_smul]
    -- The unit object is the trivial comodule on `R`.
    exact Comodule.endOfPoint_trivial (V := R) _

end Standard

end TauCeti.GeneralLinear
