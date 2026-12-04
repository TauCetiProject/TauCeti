/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.FixedTime
public import TauCeti.Examples.Dynamics.HardSphere.CollisionMap
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Examples: the derivative of the two-body map at a fixed time

**Explicit derivative.** For a unit vector `e`, diameter `ε = 1`, `a = 2e` and `u = −e`, write
`z^⊥ = z − ⟪e, z⟫ e`. The derivative of the collision map is
`DC(x, y) = (−x − 2 y^⊥, y − 2 ⟪e, y⟫ e + 2 (x + y)^⊥)`
(`TauCeti.Examples.HardSphere.fderiv_collisionMap_headOn`). In `ℝ²` with `e = (1, 0)` and the
coordinate order `(a₁, a₂, u₁, u₂)`, its rows are `(−1, 0, 0, 0)`, `(0, −1, 0, −2)`,
`(0, 0, −1, 0)`, `(0, 2, 0, 3)`. The collision happens at time `1 < 3`, so the derivative of `B_3`
with the time held fixed has determinant `1`
(`TauCeti.Examples.HardSphere.det_fderiv_twoBodyMap_headOn`).

**The time must be fixed.** In dimension one with `ε = 1`, for `u < 0` the collision time
is `τ = (1 − a)/u` and the contact point is `1`
(`TauCeti.Examples.HardSphere.collisionTime_real`). For `a > 0` (the physical states have
`a > 1`) and `τ < s`, the fixed-time map is `B_s(a, u) = (2 − a − s u, −u)`
(`TauCeti.Examples.HardSphere.twoBodyMap_real`), with determinant `1`. On `{a > 0, u < 0}` the
variable-time map `(a, u) ↦ B_{τ(a, u) + 7/10}(a, u) = (1 − (7/10) u, −u)`
(`TauCeti.Examples.HardSphere.twoBodyMap_collisionTime_add_real`) has derivative of determinant `0`
(`TauCeti.Examples.HardSphere.det_fderiv_twoBodyMap_collisionTime_add_real`).
-/

public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere

section HeadOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E}

/-- **Check: the derivative of the collision map at the head-on collision.** With
`z^⊥ = z − ⟪e, z⟫ e`, `DC(x, y) = (−x − 2 y^⊥, y − 2 ⟪e, y⟫ e + 2 (x + y)^⊥)`. -/
theorem fderiv_collisionMap_headOn (he : ‖e‖ = 1) (v : E × E) :
    fderiv ℝ (collisionMap 1) ((2 : ℝ) • e, -e) v =
      (-v.1 - (2 : ℝ) • (v.2 - ⟪e, v.2⟫_ℝ • e),
        v.2 - (2 * ⟪e, v.2⟫_ℝ) • e +
          (2 : ℝ) • (v.1 + v.2 - ⟪e, v.1 + v.2⟫_ℝ • e)) := by
  have hD : 0 < collisionDiscriminant 1 ((2 : ℝ) • e, -e).1 ((2 : ℝ) • e, -e).2 := by
    rw [collisionDiscriminant_headOn he]
    norm_num
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [fderiv_collisionMap_apply hD]
  simp only [fderiv_collisionPoint_apply hD, fderiv_collisionTime_apply hD,
    collisionTime_headOn he, collisionPoint_headOn he, collisionMap_headOn he, one_smul,
    inner_neg_right, hee, inner_add_right, inner_add_left, inner_neg_left, real_inner_smul_left]
  simp only [real_inner_comm v.1 e, real_inner_comm v.2 e]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> module

/-- **Check: `det DB_3 = 1` at the head-on collision**, the time `3` being held fixed. -/
theorem det_fderiv_twoBodyMap_headOn (he : ‖e‖ = 1) :
    LinearMap.det (fderiv ℝ (fun z : E × E ↦ twoBodyMap 1 3 z.1 z.2) ((2 : ℝ) • e, -e) :
      (E × E) →ₗ[ℝ] (E × E)) = 1 := by
  refine det_fderiv_twoBodyMap (mem_collidesBefore.2 ⟨?_, ?_, ?_⟩)
  · rw [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    norm_num
  · rw [collisionDiscriminant_headOn he]
    norm_num
  · rw [collisionTime_headOn he]
    norm_num

end HeadOn

section Real

private theorem inner_real (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  rw [RCLike.inner_apply', conj_trivial]

/-- **Check: the collision time in dimension one.** For `ε = 1` and `u < 0`, the reduced
discriminant is `u²` and the collision time is `(1 − a)/u`. -/
theorem collisionTime_real {a u : ℝ} (hu : u < 0) :
    collisionDiscriminant 1 a u = u ^ 2 ∧ collisionTime 1 a u = (1 - a) / u := by
  have hD : collisionDiscriminant 1 a u = u ^ 2 := by
    rw [collisionDiscriminant_def, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
      inner_real]
    ring
  refine ⟨hD, ?_⟩
  have hu0 : u ≠ 0 := hu.ne
  rw [collisionTime_def, hD, Real.sqrt_sq_eq_abs, abs_of_neg hu, Real.norm_eq_abs, sq_abs,
    inner_real]
  field_simp
  ring

/-- In dimension one with `ε = 1` and `u < 0`, the contact point is `1`. -/
theorem collisionPoint_real {a u : ℝ} (hu : u < 0) : collisionPoint 1 a u = 1 := by
  have hu0 : u ≠ 0 := hu.ne
  rw [collisionPoint_def, (collisionTime_real hu).2, smul_eq_mul]
  field_simp
  ring

/-- In dimension one with `ε = 1` and `u < 0`, the collision map is `(2 − a, −u)`. -/
theorem collisionMap_real {a u : ℝ} (hu : u < 0) :
    collisionMap 1 (a, u) = (2 - a, -u) := by
  have hR : (ℝ ∙ (1 : ℝ))ᗮ.reflection u = -u := by
    rw [reflection_orthogonal_singleton_apply_div_norm_sq, inner_real, norm_one,
      smul_eq_mul]
    ring
  have hu0 : u ≠ 0 := hu.ne
  rw [collisionMap_def]
  simp only [collisionPoint_real hu, hR, (collisionTime_real hu).2, smul_eq_mul]
  refine Prod.ext ?_ rfl
  dsimp only
  field_simp
  ring

/-- In dimension one with `ε = 1`, the states `a > 0`, `u < 0` with `(1 − a)/u < s` collide
strictly before time `s`; the physical states are those with `a > 1`. -/
theorem mem_collidesBefore_real {a u s : ℝ} (ha : 0 < a) (hu : u < 0) (hs : (1 - a) / u < s) :
    ((a, u) : ℝ × ℝ) ∈ collidesBefore 1 s := by
  refine mem_collidesBefore.2 ⟨?_, ?_, ?_⟩
  · rw [inner_real]
    nlinarith
  · rw [(collisionTime_real hu).1]
    nlinarith
  · rwa [(collisionTime_real hu).2]

/-- **Check: the fixed-time map in dimension one.** For `ε = 1`, `a > 0`, `u < 0` and
`(1 − a)/u < s`, `B_s(a, u) = (2 − a − s u, −u)`. -/
theorem twoBodyMap_real {a u s : ℝ} (ha : 0 < a) (hu : u < 0) (hs : (1 - a) / u < s) :
    twoBodyMap 1 s a u = (2 - a - s * u, -u) := by
  rw [twoBodyMap_eq_collisionMap (hasCollisionBy_of_mem_collidesBefore
    (mem_collidesBefore_real ha hu hs)), collisionMap_real hu]
  simp only [smul_eq_mul, Prod.mk.injEq, and_true]
  ring

/-- **Check: the variable-time map in dimension one.** For `ε = 1`, `a > 0` and `u < 0`,
`B_{τ(a, u) + 7/10}(a, u) = (1 − (7/10) u, −u)`. -/
theorem twoBodyMap_collisionTime_add_real {a u : ℝ} (ha : 0 < a) (hu : u < 0) :
    twoBodyMap 1 (collisionTime 1 a u + 7 / 10) a u = (1 - 7 / 10 * u, -u) := by
  have hu0 : u ≠ 0 := hu.ne
  rw [(collisionTime_real hu).2, twoBodyMap_real ha hu (by linarith)]
  simp only [Prod.mk.injEq, and_true]
  field_simp
  ring

/-- **Check: the time must be fixed.** For `ε = 1`, `a > 0` and `u < 0`, the variable-time map
`(a, u) ↦ B_{τ(a, u) + 7/10}(a, u)` has derivative of determinant `0`. -/
theorem det_fderiv_twoBodyMap_collisionTime_add_real {p : ℝ × ℝ} (ha : 0 < p.1) (hu : p.2 < 0) :
    LinearMap.det (fderiv ℝ (fun z : ℝ × ℝ ↦
        twoBodyMap 1 (collisionTime 1 z.1 z.2 + 7 / 10) z.1 z.2) p :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 0 := by
  have hU : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ z.2 < 0} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-(7 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have heq : (fun z : ℝ × ℝ ↦ twoBodyMap 1 (collisionTime 1 z.1 z.2 + 7 / 10) z.1 z.2) =ᶠ[𝓝 p]
      fun z ↦ ((1 : ℝ), (0 : ℝ)) + L z := by
    filter_upwards [hU.mem_nhds ⟨ha, hu⟩] with z hz
    rw [twoBodyMap_collisionTime_add_real hz.1 hz.2]
    refine Prod.ext ?_ ?_ <;> simp [L]
    ring
  have hL : HasFDerivAt (fun z : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ)) + L z) L p :=
    L.hasFDerivAt.const_add _
  rw [(hL.congr_of_eventuallyEq heq).fderiv]
  by_contra h
  have hinj := (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have h0 := (Module.End.isUnit_iff _).1 hinj |>.1
    (a₁ := ((1 : ℝ), (0 : ℝ))) (a₂ := 0) (by simp [L])
  simp at h0

end Real

end TauCeti.Examples.HardSphere
