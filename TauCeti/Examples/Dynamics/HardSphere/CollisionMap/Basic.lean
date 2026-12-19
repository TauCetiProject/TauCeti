/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Map
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Examples: the collision map of a head-on collision

For a unit vector `e`, diameter `ε = 1`, relative position `a = 2e` and relative velocity
`u = −e`, the spheres collide at time `τ = 1` at the contact point `q = e`, and the collision map
is `C(a, u) = (0, e)` (`TauCeti.Examples.HardSphere.collisionMap_headOn`). Moving freely for time
`3` gives `S_3 C(a, u) = (3e, e)`, which is the two-body map `B_3(a, u)`
(`TauCeti.Examples.HardSphere.twoBodyMap_headOn`). In `ℝ²` with `e = (1, 0)`:
`C((2, 0), (−1, 0)) = (0, (1, 0))` and `B_3((2, 0), (−1, 0)) = ((3, 0), (1, 0))`.

**Non-example.** Reflecting the velocity alone, `(a, u) ↦ (a, R_q u)` with `q ≠ 0` frozen, has
determinant `−1` (`TauCeti.Examples.HardSphere.det_prodMap_id_reflection`): the position correction
`τ (u − R_q u)` of the collision map is what makes its Jacobian `1`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}

theorem collisionDiscriminant_headOn (he : ‖e‖ = 1) :
    collisionDiscriminant 1 ((2 : ℝ) • e) (-e) = 1 := by
  rw [collisionDiscriminant_def, norm_neg, he, norm_smul, he, inner_neg_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  norm_num

theorem collisionTime_headOn (he : ‖e‖ = 1) : collisionTime 1 ((2 : ℝ) • e) (-e) = 1 := by
  rw [collisionTime_def, collisionDiscriminant_headOn he, norm_neg, he, inner_neg_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  norm_num

theorem collisionPoint_headOn (he : ‖e‖ = 1) : collisionPoint 1 ((2 : ℝ) • e) (-e) = e := by
  rw [collisionPoint_def, collisionTime_headOn he]
  module

/-- **Check: the collision map of the head-on collision** is `C(2e, −e) = (0, e)`. -/
theorem collisionMap_headOn (he : ‖e‖ = 1) : collisionMap 1 ((2 : ℝ) • e, -e) = (0, e) := by
  have hR : (ℝ ∙ e)ᗮ.reflection (-e) = e := by
    rw [map_neg, Submodule.reflection_orthogonalComplement_singleton_eq_neg, neg_neg]
  rw [collisionMap_def]
  simp only [collisionPoint_headOn he, collisionTime_headOn he, hR, one_smul]
  refine Prod.ext ?_ rfl
  module

/-- **Check: `B_3 = S_3 ∘ C` at the head-on collision**: `B_3(2e, −e) = (3e, e)`. -/
theorem twoBodyMap_headOn (he : ‖e‖ = 1) :
    twoBodyMap 1 3 ((2 : ℝ) • e) (-e) = ((3 : ℝ) • e, e) := by
  have h : HasCollisionBy 1 3 ((2 : ℝ) • e) (-e) := by
    refine (hasCollisionBy_iff _ _ _ _).2
      ⟨?_, by rw [collisionDiscriminant_headOn he]; norm_num, ?_⟩
    · rw [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      norm_num
    · rw [collisionTime_headOn he]; norm_num
  rw [twoBodyMap_eq_collisionMap h, collisionMap_headOn he]
  simp

/-- **Non-example: reflecting the velocity alone** has determinant `−1`. -/
theorem det_prodMap_id_reflection [FiniteDimensional ℝ E] {q : E} (hq : q ≠ 0) :
    LinearMap.det ((LinearMap.id : E →ₗ[ℝ] E).prodMap
      ((ℝ ∙ q)ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E)) = -1 := by
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← LinearEquiv.coe_det,
    linearEquiv_det_reflection_orthogonal_singleton hq]

end TauCeti.Examples.HardSphere
