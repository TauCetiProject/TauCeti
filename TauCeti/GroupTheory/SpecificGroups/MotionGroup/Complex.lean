/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Polar
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo.Angle

/-!
# Complex coordinates for plane motions

Every plane motion has polar coordinates with radius equal to the length of its translation
(`TauCeti.MotionGroup.exists_planePolar`). The argument of the complex translation and the
principal rotation angle give an explicit choice, even when the translation vanishes.

The complex form of the product law relates multiplication in the motion group to the
addition of two complex vectors in Graf's addition theorem. The first rotation acts on
the second vector before addition.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.1 (1)–(5), p. 165, and Miller, *Lie Theory and Special Functions*, §3-5, p. 65.
For a prior formalization see B. Braams, *lean-SFVK*, `SFVK/MotionGroups/Polar.lean`.
-/

public section

namespace TauCeti.MotionGroup

open Complex Matrix.SpecialOrthogonalGroup

/-- A motion has the given polar coordinates exactly when its complex translation is
`r exp(iφ)` and its rotation angle is `α` modulo `2π`. The radius may be signed. -/
theorem eq_planePolar_iff {g : MotionGroup 2} {r φ α : ℝ} :
    g = planePolar r φ α ↔
      orthonormalBasisOneI.repr.symm g.left.toAdd = r * exp (φ * I) ∧
        rotAngle g.right = α := by
  rw [SemidirectProduct.ext_iff, ← Multiplicative.toAdd.injective.eq_iff,
    ← orthonormalBasisOneI.repr.symm.injective.eq_iff, ← rotAngle_inj]
  simp only [planePolar_left_toAdd, map_smul, orthonormalBasisOneI_repr_symm_planePoint,
    real_smul, planePolar_right, rotAngle_planeRotation]

/-- The norm and principal argument of the translation, together with the principal
rotation angle, reconstruct the motion. This chooses direction zero for a zero translation. -/
@[simp↓]
theorem planePolar_norm_arg_rotAngle (g : MotionGroup 2) :
    planePolar ‖g.left.toAdd‖ (arg (orthonormalBasisOneI.repr.symm g.left.toAdd))
      (rotAngle g.right).toReal = g := by
  rw [eq_comm, eq_planePolar_iff]
  refine ⟨?_, (Real.Angle.coe_toReal _).symm⟩
  simpa only [LinearIsometryEquiv.norm_map] using
    (norm_mul_exp_arg_mul_I (orthonormalBasisOneI.repr.symm g.left.toAdd)).symm

/-- Every plane motion has polar coordinates with radius equal to the translation length. -/
theorem exists_planePolar (g : MotionGroup 2) :
    ∃ φ α : ℝ, g = planePolar ‖g.left.toAdd‖ φ α :=
  ⟨_, _, (planePolar_norm_arg_rotAngle g).symm⟩

/-- The complex translation of a product of polar motions. The angle of the second
translation is shifted by the rotation of the first motion. -/
theorem orthonormalBasisOneI_repr_symm_planePolar_mul_planePolar_left_toAdd
    (r₁ φ₁ α₁ r₂ φ₂ α₂ : ℝ) :
    orthonormalBasisOneI.repr.symm (planePolar r₁ φ₁ α₁ * planePolar r₂ φ₂ α₂).left.toAdd =
      r₁ * exp (φ₁ * I) + r₂ * exp ((φ₂ + α₁) * I) := by
  rw [planePolar_mul_planePolar_left_toAdd]
  simp only [map_add, map_smul, orthonormalBasisOneI_repr_symm_planePoint, real_smul, ofReal_add]

end TauCeti.MotionGroup
