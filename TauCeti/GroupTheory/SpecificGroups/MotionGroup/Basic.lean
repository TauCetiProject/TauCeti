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
`LinearIsometryEquiv.multiplicativeAutHom`. The action of `SO(n)` on the translations is named
`MotionGroup.rotationAction`. The action of the motion group on Euclidean space is
`MotionGroup.motionApply`, with `motionApply g x = a + k x` for `g = (a, k)`; it is an action
(`MotionGroup.motionApply_one`, `MotionGroup.motionApply_mul`), and the inverse motion acts by
`x ↦ k⁻¹ (x − a)` (`MotionGroup.motionApply_inv`). The translation and rotation coordinates are
`SemidirectProduct.left` (with the `Multiplicative` type tag) and `SemidirectProduct.right`.

The multiplication convention is `(a, k) * (b, l) = (a + k b, k l)`; see Vilenkin–Klimyk,
*Representation of Lie Groups and Special Functions*, vol. 1, §4.1.1 for the planar case.
-/

public section

namespace TauCeti

namespace MotionGroup

/-- The standard action of `SO(n)` on the multiplicatively tagged translation group. -/
noncomputable def rotationAction (n : ℕ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →* MulAut (Multiplicative (EuclideanSpace ℝ (Fin n))) :=
  LinearIsometryEquiv.multiplicativeAutHom.comp
    (Matrix.UnitaryGroup.toLinearIsometryEquiv.toMonoidHom.comp
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup))

/-- A rotation acts on translations by its matrix action on Euclidean space. -/
@[simp]
theorem rotationAction_apply (n : ℕ) (k : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (v : Multiplicative (EuclideanSpace ℝ (Fin n))) :
    rotationAction n k v =
      Multiplicative.ofAdd ((k : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v.toAdd) := by
  rw [rotationAction]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    LinearIsometryEquiv.multiplicativeAutHom_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Submonoid.coe_inclusion, Matrix.toLpLin_apply]

end MotionGroup

/-- The Euclidean motion group `ℝⁿ ⋊ SO(n)` for the standard matrix action on Euclidean space.
The translation factor is written multiplicatively for `SemidirectProduct`. -/
noncomputable abbrev MotionGroup (n : ℕ) :=
  Multiplicative (EuclideanSpace ℝ (Fin n)) ⋊[MotionGroup.rotationAction n]
    Matrix.specialOrthogonalGroup (Fin n) ℝ

namespace MotionGroup

variable {n : ℕ}

/-- The translation of a product adds the first translation to the rotated second translation. -/
@[simp↓]
theorem mul_left_toAdd (g h : MotionGroup n) :
    (g * h).left.toAdd =
      g.left.toAdd + (g.right : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin h.left.toAdd := by
  simp only [SemidirectProduct.mul_left, toAdd_mul, rotationAction_apply, toAdd_ofAdd]

/-- The additive translation coordinate of the identity motion is zero. -/
@[simp↓]
theorem one_left_toAdd : (1 : MotionGroup n).left.toAdd = 0 := by
  rw [SemidirectProduct.one_left, toAdd_one]

/-- The translation of an inverse is the negated translation rotated by the inverse rotation. -/
@[simp↓]
theorem inv_left_toAdd (g : MotionGroup n) :
    g⁻¹.left.toAdd = -(↑(g.right⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin g.left.toAdd := by
  simp only [SemidirectProduct.inv_left, rotationAction_apply, toAdd_ofAdd, toAdd_inv, map_neg]

/-- The product adds the rotated second translation to the first and multiplies the rotations. -/
theorem mk_mul_mk {a b : EuclideanSpace ℝ (Fin n)}
    {k l : Matrix.specialOrthogonalGroup (Fin n) ℝ} :
    (⟨Multiplicative.ofAdd a, k⟩ : MotionGroup n) * ⟨Multiplicative.ofAdd b, l⟩ =
      ⟨Multiplicative.ofAdd (a + (k : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin b), k * l⟩ := by
  simp only [SemidirectProduct.mul_def, rotationAction_apply, toAdd_ofAdd, ofAdd_add]

/-- The identity motion has zero translation and identity rotation. -/
theorem one_eq_mk : (1 : MotionGroup n) = ⟨Multiplicative.ofAdd 0, 1⟩ := by
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
  simp only [one_left_toAdd, toAdd_ofAdd]

/-- The inverse motion has inverse rotation and the negation of the translation rotated back by
that inverse. -/
theorem inv_mk {a : EuclideanSpace ℝ (Fin n)} {k : Matrix.specialOrthogonalGroup (Fin n) ℝ} :
    (⟨Multiplicative.ofAdd a, k⟩ : MotionGroup n)⁻¹ =
      ⟨Multiplicative.ofAdd (-(↑(k⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin a), k⁻¹⟩ := by
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
  simp only [inv_left_toAdd, toAdd_ofAdd]

/-- The action of a motion `g = (a, k)` on Euclidean space: `x ↦ a + k x`. -/
noncomputable def motionApply (g : MotionGroup n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  g.left.toAdd + (g.right : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x

/-- Unfolding lemma for `motionApply`. -/
theorem motionApply_def (g : MotionGroup n) (x : EuclideanSpace ℝ (Fin n)) :
    motionApply g x = g.left.toAdd + (g.right : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x := (rfl)

/-- The identity motion acts trivially. -/
@[simp]
theorem motionApply_one (x : EuclideanSpace ℝ (Fin n)) : motionApply 1 x = x := by
  simp [motionApply_def]

/-- `motionApply` is an action: `(g h) x = g (h x)`. -/
theorem motionApply_mul (g h : MotionGroup n) (x : EuclideanSpace ℝ (Fin n)) :
    motionApply (g * h) x = motionApply g (motionApply h x) := by
  simp only [motionApply_def, mul_left_toAdd, SemidirectProduct.mul_right, map_add, add_assoc,
    Submonoid.coe_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- The inverse motion acts by `x ↦ k⁻¹ (x − a)`. -/
theorem motionApply_inv (g : MotionGroup n) (x : EuclideanSpace ℝ (Fin n)) :
    motionApply g⁻¹ x =
      (↑(g.right⁻¹) : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (x - g.left.toAdd) := by
  rw [motionApply_def, inv_left_toAdd, SemidirectProduct.inv_right, map_sub]
  abel

/-- The translation length of a relative motion is the distance between the translations.
This identifies radial kernels on the group with Euclidean distance kernels. -/
theorem norm_inv_mul_left_toAdd (g h : MotionGroup n) :
    ‖(g⁻¹ * h).left.toAdd‖ = ‖h.left.toAdd - g.left.toAdd‖ := by
  rw [mul_left_toAdd, inv_left_toAdd, SemidirectProduct.inv_right, neg_add_eq_sub, ← map_sub]
  let k := Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g.right⁻¹
  simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, k, Submonoid.coe_inclusion,
    Matrix.toLpLin_apply] using
    (Matrix.UnitaryGroup.toLinearIsometryEquiv k).norm_map (h.left.toAdd - g.left.toAdd)

end MotionGroup

end TauCeti
