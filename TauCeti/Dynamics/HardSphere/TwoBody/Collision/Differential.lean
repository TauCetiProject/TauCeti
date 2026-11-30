/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Time

/-!
# Differential of the hard-sphere contact time

At positive reduced discriminant the smaller contact root is transverse. Implicit
differentiation of the squared contact equation gives the differentials of the collision time and
of the contact point. These are the differentials used in the two-body collision-map Jacobian
calculation.
-/

public section

open Filter ContinuousLinearMap
open scoped Topology

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The differential of the collision time in the direction `(da, du)` is
`-⟪q, da + τ • du⟫ / ⟪q, u⟫`, where `τ` is the smaller root and `q` the contact point. -/
theorem hasFDerivAt_collisionTime {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) :
    let τ := collisionTime ε p.fst p.snd
    let q := collisionPoint ε p.fst p.snd
    HasFDerivAt (fun z : E × E ↦ collisionTime ε z.fst z.snd)
      (-(inner ℝ q p.snd)⁻¹ • (innerSL ℝ q).comp (fst ℝ E E + τ • snd ℝ E E)) p := by
  intro τ q
  have hDe := eventually_collisionDiscriminant_pos hD
  have ht : HasFDerivAt (fun z : E × E ↦ collisionTime ε z.fst z.snd)
      (fderiv ℝ (fun z : E × E ↦ collisionTime ε z.fst z.snd) p) p :=
    (((contDiffOn_collisionTime (n := 1) ε).contDiffAt hDe).differentiableAt
      (by simp)).hasFDerivAt
  have hq : HasFDerivAt (fun z : E × E ↦ collisionPoint ε z.fst z.snd)
      (fst ℝ E E + (τ • snd ℝ E E +
        (fderiv ℝ (fun z : E × E ↦ collisionTime ε z.fst z.snd) p).smulRight p.snd)) p := by
    simp only [collisionPoint_def]
    exact hasFDerivAt_fst.add (ht.smul hasFDerivAt_snd)
  have hn : (fun z : E × E ↦ ‖collisionPoint ε z.fst z.snd‖ ^ 2) =ᶠ[𝓝 p] fun _ ↦ ε ^ 2 :=
    hDe.mono fun z hz ↦ norm_sq_collisionPoint (ne_zero_of_collisionDiscriminant_pos hz) hz.le
  have hzero := (hq.norm_sq.congr_of_eventuallyEq hn.symm).unique
    (hasFDerivAt_const (ε ^ 2) p)
  have hne : inner ℝ q p.snd ≠ 0 :=
    ((inner_collisionPoint_velocity_lt_zero_iff
      (ne_zero_of_collisionDiscriminant_pos hD)).mpr hD).ne
  refine ht.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv := DFunLike.congr_fun hzero v
  simp only [smul_apply, comp_apply, add_apply, smulRight_apply,
    zero_apply, innerSL_apply_apply, inner_add_right, real_inner_smul_right,
    two_smul, smul_eq_mul] at hv ⊢
  field_simp [hne]
  linarith

/-- The derivative of the contact point is the free shear derivative plus the velocity times
the collision-time differential. -/
theorem hasFDerivAt_collisionPoint {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) :
    let τ := collisionTime ε p.fst p.snd
    let q := collisionPoint ε p.fst p.snd
    HasFDerivAt (fun z : E × E ↦ collisionPoint ε z.fst z.snd)
      (fst ℝ E E + (τ • snd ℝ E E +
        (-(inner ℝ q p.snd)⁻¹ • (innerSL ℝ q).comp (fst ℝ E E + τ • snd ℝ E E)).smulRight
          p.snd)) p := by
  rw [funext fun z : E × E ↦ collisionPoint_def ε z.fst z.snd]
  exact hasFDerivAt_fst.add ((hasFDerivAt_collisionTime hD).smul hasFDerivAt_snd)

/-- Evaluate the derivative of the smaller contact root on a displacement–velocity variation. -/
theorem fderiv_collisionTime_apply {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) (v : E × E) :
    let τ := collisionTime ε p.fst p.snd
    let q := collisionPoint ε p.fst p.snd
    fderiv ℝ (fun z : E × E ↦ collisionTime ε z.fst z.snd) p v =
      -inner ℝ q (v.fst + τ • v.snd) / inner ℝ q p.snd := by
  dsimp only
  rw [(hasFDerivAt_collisionTime hD).fderiv]
  simp only [smul_apply, comp_apply, add_apply, innerSL_apply_apply, smul_eq_mul, coe_fst',
    coe_snd']
  ring

/-- Evaluate the contact-point derivative on a variation of displacement and velocity. -/
theorem fderiv_collisionPoint_apply {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) (v : E × E) :
    let τ := collisionTime ε p.fst p.snd
    let q := collisionPoint ε p.fst p.snd
    let w := v.fst + τ • v.snd
    fderiv ℝ (fun z : E × E ↦ collisionPoint ε z.fst z.snd) p v =
      w + (-inner ℝ q w / inner ℝ q p.snd) • p.snd := by
  dsimp only
  rw [(hasFDerivAt_collisionPoint hD).fderiv, ← (hasFDerivAt_collisionTime hD).fderiv]
  simp only [add_apply, smul_apply, smulRight_apply, coe_fst', coe_snd',
    fderiv_collisionTime_apply hD, add_assoc]

private theorem fderiv_collisionDiscriminant_apply_fst (ε : ℝ) (p : E × E) (v : E) :
    fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p (v, 0) =
      2 * inner ℝ p.fst p.snd * inner ℝ v p.snd -
        ‖p.snd‖ ^ 2 * (2 * inner ℝ p.fst v) := by
  have hi := (hasFDerivAt_fst (p := p)).inner ℝ hasFDerivAt_snd
  have hu := (hasFDerivAt_snd (p := p)).norm_sq
  have ha := (hasFDerivAt_fst (p := p)).norm_sq
  have hp := (hi.pow 2).sub (hu.mul (ha.sub (hasFDerivAt_const (ε ^ 2) p)))
  have h : HasFDerivAt (𝕜 := ℝ) (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) _ p :=
    hp.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      collisionDiscriminant_def ε z.fst z.snd)
  rw [h.fderiv]
  simp only [sub_apply, add_apply, smul_apply, comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply, innerSL_apply_apply]
  simp [smul_eq_mul]

/-- At a grazing state with nonzero relative velocity and nonzero radius, the reduced
discriminant has a surjective differential. -/
theorem surjective_fderiv_collisionDiscriminant_of_grazing {ε : ℝ} (hε : ε ≠ 0)
    {p : E × E} (hu : p.snd ≠ 0) (hD : collisionDiscriminant ε p.fst p.snd = 0) :
    Function.Surjective (fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p) := by
  let t := collisionTime ε p.fst p.snd
  let q := collisionPoint ε p.fst p.snd
  have hqu : inner ℝ q p.snd = 0 := by
    simp only [q, inner_collisionPoint_velocity ε p.fst hu, hD, Real.sqrt_zero, neg_zero]
  have hn : ‖q‖ ^ 2 = ε ^ 2 := norm_sq_collisionPoint hu (by rw [hD])
  have ha : p.fst = q - t • p.snd := by
    dsimp only [q, t]
    rw [collisionPoint_def, add_sub_cancel_right]
  have hU : inner ℝ p.snd q = 0 := (real_inner_comm _ _).trans hqu
  have haq : inner ℝ p.fst q = ε ^ 2 := by
    rw [ha]
    simp only [inner_sub_left, real_inner_smul_left, hU, mul_zero, sub_zero,
      real_inner_self_eq_norm_sq, hn]
  let f := fderiv ℝ (fun z : E × E ↦ collisionDiscriminant ε z.fst z.snd) p
  have hf : f (q, 0) ≠ 0 := by
    simp only [f, fderiv_collisionDiscriminant_apply_fst, hqu, haq, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ hε)))
  exact LinearMap.surjective_iff_ne_zero (f := f.toLinearMap) |>.mpr fun h ↦
    hf (by rw [← ContinuousLinearMap.coe_coe, h, LinearMap.zero_apply])

end TauCeti.HardSphere
