/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Group

/-!
# The Euclidean motion group

`TauCeti.MotionGroup` is the group of translations and special orthogonal matrices, built using
`SemidirectProduct`, `Matrix.UnitaryGroup.toLinearIsometryEquiv` and
`LinearIsometryEquiv.multiplicativeAutHom`. The translation and rotation coordinates are
`SemidirectProduct.left` (with the `Multiplicative` type tag) and `SemidirectProduct.right`.

The multiplication convention is `(a, k) * (b, l) = (a + k b, k l)`; see Vilenkin–Klimyk,
*Representation of Lie Groups and Special Functions*, vol. 1, §4.1.1 for the planar case.
-/

public section

namespace TauCeti

/-- The Euclidean motion group `ℝⁿ ⋊ SO(n)` for the standard matrix action on Euclidean space.
The translation factor is written multiplicatively for `SemidirectProduct`. -/
noncomputable abbrev MotionGroup (n : ℕ) :=
  Multiplicative (EuclideanSpace ℝ (Fin n)) ⋊[
    LinearIsometryEquiv.multiplicativeAutHom.comp
      (Matrix.UnitaryGroup.toLinearIsometryEquiv.toMonoidHom.comp
        (Submonoid.inclusion (Matrix.specialUnitaryGroup_le_unitaryGroup)))]
    Matrix.specialOrthogonalGroup (Fin n) ℝ

namespace MotionGroup

variable {n : ℕ}

/-- The product adds the rotated second translation to the first and multiplies the rotations. -/
@[simp↓]
theorem mk_mul_mk {a b : EuclideanSpace ℝ (Fin n)}
    {k l : Matrix.specialOrthogonalGroup (Fin n) ℝ} :
    (⟨Multiplicative.ofAdd a, k⟩ : MotionGroup n) * ⟨Multiplicative.ofAdd b, l⟩ =
      ⟨Multiplicative.ofAdd (a + (k : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin b), k * l⟩ := by
  simp only [SemidirectProduct.mul_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    LinearIsometryEquiv.multiplicativeAutHom_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Submonoid.coe_inclusion, toAdd_ofAdd, Matrix.toLpLin_apply, ofAdd_add]

/-- The identity motion has zero translation and identity rotation. Simplification keeps the
identity in the form `1` so that generic group rules such as `one_mul` can still apply. -/
@[simp ←]
theorem one_eq_mk : (1 : MotionGroup n) = ⟨Multiplicative.ofAdd 0, 1⟩ := rfl

/-- The inverse motion has inverse rotation and the negation of the translation rotated back by
that inverse. -/
@[simp↓]
theorem inv_mk {a : EuclideanSpace ℝ (Fin n)} {k : Matrix.specialOrthogonalGroup (Fin n) ℝ} :
    (⟨Multiplicative.ofAdd a, k⟩ : MotionGroup n)⁻¹ =
      ⟨Multiplicative.ofAdd (-(↑(k⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin a), k⁻¹⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  simp only [SemidirectProduct.inv_left, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    LinearIsometryEquiv.multiplicativeAutHom_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Submonoid.coe_inclusion, ← ofAdd_neg, toAdd_ofAdd]
  have h : (↑(k⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (-a) =
      -(↑(k⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin a := map_neg _ _
  exact congrArg Multiplicative.ofAdd h

end MotionGroup

end TauCeti
