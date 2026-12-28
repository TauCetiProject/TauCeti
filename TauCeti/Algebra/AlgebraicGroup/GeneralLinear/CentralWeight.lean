/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Center
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TensorPowDet
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Scalar
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Character
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarPoint
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Scalar matrices on the representations `V^⊗m ⊗ det ^ a` of `GLₙ`

Let `V` be the standard representation of `GLₙ` over a commutative ring `R`. The scalar matrix of a
unit `t` acts on `V^⊗m ⊗ det ^ a` by `t ^ (m + n * a)`. For the universal unit `T` of `R[T;T⁻¹]`
this shows that there are no nonzero morphisms from `V^⊗m ⊗ det ^ a` to `V^⊗l ⊗ det ^ b` unless
`m + n * a = l + n * b`. This holds over every commutative ring, since the powers of `T` are
linearly independent over it.

## Main declarations

* `TauCeti.GeneralLinear.endOfPoint_scalarTorusPoints`: the action of the scalar matrices on `V`.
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

/-- Let the scalar matrices act on representations `M` and `N` of `GLₙ` by the `k`-th and the `l`-th
power, which can be tested on the universal unit `T`. **If `k ≠ l`, then every morphism from `M` to
`N` is zero.** -/
theorem hom_eq_zero_of_endOfPoint_scalarTorusPoints
    {M N : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)} {k l : ℤ}
    (hM : Comodule.endOfPoint M (scalarTorusPoints n (toConv (AlgHom.id R R[T;T⁻¹]))).ofConv =
      (LaurentPolynomial.T k : R[T;T⁻¹]) • LinearMap.id)
    (hN : Comodule.endOfPoint N (scalarTorusPoints n (toConv (AlgHom.id R R[T;T⁻¹]))).ofConv =
      (LaurentPolynomial.T l : R[T;T⁻¹]) • LinearMap.id)
    (h : k ≠ l) (f : M ⟶ N) : f = 0 :=
  -- Compare the coefficients at the `k`-th power of `T`.
  FGComoduleCat.hom_eq_zero_of_endOfPoint_eq_smul_id hM hN (LaurentPolynomial.lcoeff R k)
    (by rw [LaurentPolynomial.lcoeff_apply, LaurentPolynomial.T_apply, ite_eq_left rfl])
    (by rw [LaurentPolynomial.lcoeff_apply, LaurentPolynomial.T_apply, ite_eq_right h]) f

/-- **Morphisms from `V^⊗m ⊗ det ^ a` to `V^⊗l ⊗ det ^ b` vanish** unless `m + n * a = l + n * b`,
for the standard representation `V` of `GLₙ`. -/
theorem tensorPowDet_hom_eq_zero {p q : ℕ × ℤ} (h : (p.1 + n * p.2 : ℤ) ≠ q.1 + n * q.2)
    (f : tensorPowDet R n p ⟶ tensorPowDet R n q) : f = 0 :=
  hom_eq_zero_of_endOfPoint_scalarTorusPoints
    (by rw [endOfPoint_tensorPowDet_scalarTorusPoints,
      MultiplicativeGroup.val_pointsMulEquiv_id_zpow])
    (by rw [endOfPoint_tensorPowDet_scalarTorusPoints,
      MultiplicativeGroup.val_pointsMulEquiv_id_zpow]) h f

section Standard

attribute [local instance] standardComodule

/-- **The standard representation of `GLₙ` has no nonzero invariant bilinear form.** For `n = 2`
this is the difference from `SL₂`, where the determinant is such a form. -/
theorem standard_tensor_hom_unit_eq_zero
    (f : (FGComoduleCat.of (Fin n → R) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n)) ⊗
      FGComoduleCat.of (Fin n → R) ⟶ 𝟙_ _) : f = 0 := by
  have hV := endOfPoint_scalarTorusPoints (R := R) (n := n) (toConv (AlgHom.id R R[T;T⁻¹]))
  rw [← zpow_one (MultiplicativeGroup.pointsMulEquiv _),
    MultiplicativeGroup.val_pointsMulEquiv_id_zpow] at hV
  refine hom_eq_zero_of_endOfPoint_scalarTorusPoints (k := 1 + 1) (l := 0) ?_ ?_ (by decide) f
  · rw [LaurentPolynomial.T_add]
    -- The tensor product of two objects is the tensor product of comodules.
    exact Comodule.endOfPoint_tensor_eq_smul_id hV hV
  · rw [LaurentPolynomial.T_zero, one_smul]
    -- The unit object is the trivial comodule on `R`.
    exact Comodule.endOfPoint_trivial (V := R) _

end Standard

end TauCeti.GeneralLinear
