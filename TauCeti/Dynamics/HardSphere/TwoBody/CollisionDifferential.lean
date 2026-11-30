/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.CollisionTime

/-!
# Differential of the hard-sphere contact time

At positive reduced discriminant the smaller contact root is transverse. Implicit
differentiation of the squared contact equation gives the differential of the collision time.
This is the differential used in the two-body collision-map Jacobian calculation.
-/

public section

open Filter ContinuousLinearMap
open scoped Topology

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The relative displacement at the smaller contact root. -/
noncomputable def collisionPoint (ε : ℝ) (a u : E) : E :=
  a + collisionTime ε a u • u

/-- The contact point is the displacement at the smaller root of the contact equation. -/
theorem collisionPoint_def (ε : ℝ) (a u : E) :
    collisionPoint ε a u = a + collisionTime ε a u • u := (rfl)

private theorem norm_sq_collisionPoint {ε : ℝ} {a u : E}
    (hD : 0 < collisionDiscriminant ε a u) : ‖collisionPoint ε a u‖ ^ 2 = ε ^ 2 := by
  have hu : u ≠ 0 := fun h ↦ by simp [collisionDiscriminant_def, h] at hD
  have h := norm_sq_sub_radius_sq_mul_velocity_sq ε a u (collisionTime ε a u)
  rw [inner_collisionTime_velocity ε a hu, neg_sq, Real.sq_sqrt hD.le, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)))

private theorem differentiableAt_collisionTime {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) :
    DifferentiableAt ℝ (fun z : E × E ↦ collisionTime ε z.fst z.snd) p :=
  ((contDiffOn_collisionTime (n := 1) ε).contDiffAt
    ((isOpen_lt continuous_const (contDiff_collisionDiscriminant (n := 0) ε).continuous).mem_nhds
      hD)).differentiableAt (by simp)

/-- The derivative of the contact point is the free shear derivative plus the velocity times
the collision-time differential. -/
theorem hasFDerivAt_collisionPoint {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) :
    let τ := collisionTime ε p.fst p.snd
    HasFDerivAt (fun z : E × E ↦ collisionPoint ε z.fst z.snd)
      (fst ℝ E E + (τ • snd ℝ E E +
        (fderiv ℝ (fun z : E × E ↦ collisionTime ε z.fst z.snd) p).smulRight p.snd)) p := by
  simp only [collisionPoint_def]
  exact hasFDerivAt_fst.add
    ((differentiableAt_collisionTime hD).hasFDerivAt.smul hasFDerivAt_snd)

/-- The differential of the collision time in the direction `(da, du)` is
`-⟪q, da + τ • du⟫ / ⟪q, u⟫`, where `τ` is the smaller root and `q` the contact point. -/
theorem hasFDerivAt_collisionTime {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) :
    let τ := collisionTime ε p.fst p.snd
    let q := collisionPoint ε p.fst p.snd
    HasFDerivAt (fun z : E × E ↦ collisionTime ε z.fst z.snd)
      (-(inner ℝ q p.snd)⁻¹ • (innerSL ℝ q).comp (fst ℝ E E + τ • snd ℝ E E)) p := by
  dsimp only
  let τ (z : E × E) := collisionTime ε z.fst z.snd
  let q (z : E × E) := collisionPoint ε z.fst z.snd
  let τ' := fderiv ℝ τ p
  have ht : HasFDerivAt τ τ' p := (differentiableAt_collisionTime hD).hasFDerivAt
  have hq : HasFDerivAt q (fst ℝ E E + (τ p • snd ℝ E E + τ'.smulRight p.snd)) p :=
    hasFDerivAt_collisionPoint hD
  have hn : (fun z ↦ ‖q z‖ ^ 2) =ᶠ[𝓝 p] fun _ ↦ ε ^ 2 := by
    have he : ∀ᶠ z in 𝓝 p, 0 < collisionDiscriminant ε z.fst z.snd :=
      (isOpen_lt continuous_const
        (contDiff_collisionDiscriminant (n := 0) ε).continuous).mem_nhds hD
    exact he.mono fun z hz ↦ norm_sq_collisionPoint hz
  have hzero := (hq.norm_sq.congr_of_eventuallyEq hn.symm).unique
    (hasFDerivAt_const (ε ^ 2) p)
  have hu : p.snd ≠ 0 := fun h ↦ by simp [collisionDiscriminant_def, h] at hD
  have hne : inner ℝ (q p) p.snd ≠ 0 :=
    ((inner_collisionTime_velocity_lt_zero_iff hu).mpr hD).ne
  refine ht.congr_fderiv ?_
  -- Express the derivative in terms of the two functions named above.
  change τ' = -(inner ℝ (q p) p.snd)⁻¹ •
    (innerSL ℝ (q p)).comp (fst ℝ E E + τ p • snd ℝ E E)
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun hzero v
  simp only [smul_apply, comp_apply, add_apply, smulRight_apply,
    zero_apply, innerSL_apply_apply, inner_add_right, real_inner_smul_right,
    two_smul, smul_eq_mul] at hv ⊢
  field_simp [hne]
  linarith

/-- Evaluate the derivative of the smaller contact root on a displacement–velocity variation. -/
theorem fderiv_collisionTime_apply {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) (v : E × E) :
    let τ := collisionTime ε p.fst p.snd
    let q := collisionPoint ε p.fst p.snd
    fderiv ℝ (fun z : E × E ↦ collisionTime ε z.fst z.snd) p v =
      -inner ℝ q (v.fst + τ • v.snd) / inner ℝ q p.snd := by
  dsimp only
  rw [(hasFDerivAt_collisionTime hD).fderiv]
  simp only [smul_apply, comp_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
  rw [div_eq_mul_inv, neg_mul, neg_mul, mul_comm]
  -- The projection maps evaluate to the coordinates of the variation.
  rfl

/-- Evaluate the contact-point derivative on a variation of displacement and velocity. -/
theorem fderiv_collisionPoint_apply {ε : ℝ} {p : E × E}
    (hD : 0 < collisionDiscriminant ε p.fst p.snd) (v : E × E) :
    let τ := collisionTime ε p.fst p.snd
    let q := collisionPoint ε p.fst p.snd
    let w := v.fst + τ • v.snd
    fderiv ℝ (fun z : E × E ↦ collisionPoint ε z.fst z.snd) p v =
      w + (-inner ℝ q w / inner ℝ q p.snd) • p.snd := by
  dsimp only
  rw [(hasFDerivAt_collisionPoint hD).fderiv]
  simp only [add_apply, smul_apply, smulRight_apply, fderiv_collisionTime_apply hD]
  exact (add_assoc _ _ _).symm

end TauCeti.HardSphere
