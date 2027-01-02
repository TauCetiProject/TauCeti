/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Radial rescalings of a real normed space

For a *radial profile* `b : ℝ → ℝ`, the radial rescaling `TauCeti.radialRescale b` of a real normed
space `E` is `x ↦ b ‖x‖ • x`: it scales each point by the factor `b r` given by its radius `r =
‖x‖`, moving it along the line through it and the origin, and along its ray when `b r ≥ 0`. Only the
values of `b` on `[0, ∞)` matter. Derivatives of these maps are in
`TauCeti.Analysis.InnerProductSpace.Radial.Rescale`.

## Main declarations

* `TauCeti.radialRescale`: the radial rescaling `x ↦ b ‖x‖ • x`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  American Mathematical Society Colloquium Publications **52** (2012), the proof of
  Theorem 9.4.7.
-/

public section

open Set Metric Filter
open scoped Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ → ℝ} {x : E}

/-- The radial rescaling `x ↦ b ‖x‖ • x` of a real normed space with radial profile
`b : ℝ → ℝ`. Only the values of `b` on `[0, ∞)` matter. -/
noncomputable def radialRescale (b : ℝ → ℝ) (x : E) : E := b ‖x‖ • x

theorem radialRescale_apply (b : ℝ → ℝ) (x : E) : radialRescale b x = b ‖x‖ • x := (rfl)

@[simp]
theorem radialRescale_zero (b : ℝ → ℝ) : radialRescale b (0 : E) = 0 := by
  simp [radialRescale_apply]

theorem norm_radialRescale (b : ℝ → ℝ) (x : E) : ‖radialRescale b x‖ = |b ‖x‖| * ‖x‖ := by
  rw [radialRescale_apply, norm_smul, Real.norm_eq_abs]

theorem radialRescale_of_eq_zero (h : b ‖x‖ = 0) : radialRescale b x = 0 := by
  simp [radialRescale_apply, h]

theorem radialRescale_of_eq_one (h : b ‖x‖ = 1) : radialRescale b x = x := by
  simp [radialRescale_apply, h]

/-- A profile vanishing near `0` (on the right) gives a rescaling vanishing near the origin. -/
theorem radialRescale_eventuallyEq_zero (h0 : b =ᶠ[𝓝[≥] 0] 0) :
    radialRescale b =ᶠ[𝓝 (0 : E)] 0 := by
  have : Tendsto (fun h : E => ‖h‖) (𝓝 0) (𝓝[≥] 0) := by
    simpa using tendsto_norm_sub_self_nhdsGE (0 : E)
  filter_upwards [this.eventually h0] with y hy
  exact radialRescale_of_eq_zero hy

/-- A profile vanishing on `[0, δ]` collapses the closed ball of radius `δ` to the origin. -/
theorem eqOn_radialRescale_closedBall {δ : ℝ} (h : ∀ r ∈ Icc 0 δ, b r = 0) :
    EqOn (radialRescale b) 0 (closedBall (0 : E) δ) := fun x hx =>
  radialRescale_of_eq_zero (h _ ⟨norm_nonneg x, mem_closedBall_zero_iff.1 hx⟩)

/-- A profile equal to `1` on `[R, ∞)` gives the identity outside the open ball of radius `R`. -/
theorem eqOn_radialRescale_compl_ball {R : ℝ} (h : ∀ r, R ≤ r → b r = 1) :
    EqOn (radialRescale b) id (ball (0 : E) R)ᶜ := fun x hx =>
  radialRescale_of_eq_one (h _ (by simpa using hx))

/-- A radial rescaling does not increase the norm of `x` when `|b ‖x‖| ≤ 1`. -/
theorem norm_radialRescale_le (h : |b ‖x‖| ≤ 1) : ‖radialRescale b x‖ ≤ ‖x‖ := by
  rw [norm_radialRescale]
  exact mul_le_of_le_one_left (norm_nonneg x) h

/-- A profile with `|b| ≤ 1` on `[0, ∞)` maps every open ball about the origin into itself. -/
theorem mapsTo_radialRescale_ball (h : ∀ r, 0 ≤ r → |b r| ≤ 1) (R : ℝ) :
    MapsTo (radialRescale b) (ball (0 : E) R) (ball 0 R) := fun x hx => by
  rw [mem_ball_zero_iff] at hx ⊢
  exact (norm_radialRescale_le (h _ (norm_nonneg x))).trans_lt hx

/-- A profile with `|b| ≤ 1` on `[0, ∞)` maps every closed ball about the origin into itself. -/
theorem mapsTo_radialRescale_closedBall (h : ∀ r, 0 ≤ r → |b r| ≤ 1) (R : ℝ) :
    MapsTo (radialRescale b) (closedBall (0 : E) R) (closedBall 0 R) := fun x hx => by
  rw [mem_closedBall_zero_iff] at hx ⊢
  exact (norm_radialRescale_le (h _ (norm_nonneg x))).trans hx

/-- A radial rescaling whose profile vanishes at a positive radius `δ` is not injective on a
nontrivial space, whatever the sign of its Jacobian: it sends the sphere of radius `δ` and the
origin to the origin. -/
theorem not_injective_radialRescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {δ : ℝ} (hδ : 0 < δ) (h : b δ = 0) :
    ¬Function.Injective (radialRescale (E := E) b) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E hδ.le
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hv ▸ hδ)
  intro hinj
  refine hv0 (hinj ?_)
  rw [radialRescale_zero, radialRescale_of_eq_zero (hv ▸ h)]

end TauCeti
