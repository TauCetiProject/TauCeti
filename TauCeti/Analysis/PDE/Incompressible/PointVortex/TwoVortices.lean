/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.PointVortex.Maximal
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.RCLike.DivConj

/-!
# The motion of two point vortices

Two point vortices with circulations `Γ₀` and `Γ₁`, at distance `d > 0` from each other, stay at
this distance for all times. The separation `w = z₀ - z₁` satisfies
`w' = (i / 2π) (Γ₀ + Γ₁) w / |w|²`, and there are two cases.

* If `Γ₀ + Γ₁ ≠ 0`, both vortices rotate rigidly about the centre of vorticity
  `(Γ₀ z₀ + Γ₁ z₁) / (Γ₀ + Γ₁)` with angular velocity `(Γ₀ + Γ₁) / (2π d²)`.
* If `Γ₀ + Γ₁ = 0`, both translate with the same constant velocity `-(i Γ₀ / 2π) w / d²`, of speed
  `|Γ₀| / (2π d)` and perpendicular to their separation.

These motions exist for all times, so they are the maximal solutions, and every solution on an
interval is a piece of one of them.

## Main results

* `TauCeti.PointVortex.IsSolutionOn.hasDerivWithinAt_sub`: the equation for the separation.
* `TauCeti.PointVortex.norm_velocity_fin_two` gives each vortex's speed for arbitrary circulations.
  `TauCeti.PointVortex.inner_velocity_fin_two_sub_eq_zero` gives perpendicularity to the separation.
* `TauCeti.PointVortex.rotatingPair`, with `TauCeti.PointVortex.isMaximalSolution_rotatingPair` and
  `TauCeti.PointVortex.IsSolutionOn.eq_rotatingPair`: the rotating pair.
* `TauCeti.PointVortex.translatingPair`, with
  `TauCeti.PointVortex.isMaximalSolution_translatingPair` and
  `TauCeti.PointVortex.IsSolutionOn.eq_translatingPair`: the translating pair, whose common speed
  is given by `TauCeti.PointVortex.norm_velocity_fin_two_of_add_eq_zero`.
* `TauCeti.PointVortex.IsSolutionOn.norm_sub_eq`: the distance is conserved in both cases.

## References

* P. K. Newton, *The N-Vortex Problem: Analytical Techniques*, Applied Mathematical Sciences 145,
  Springer (2001), Chapter 2.
-/

public section

noncomputable section

namespace TauCeti.PointVortex

open Complex Function Set
open scoped ComplexConjugate Real RealInnerProductSpace

variable {Γ : Fin 2 → ℝ} {z : ℝ → Fin 2 → ℂ} {s : Set ℝ} {t₀ t : ℝ}

/-! ### The velocities of two vortices -/

/-- The first of two vortices moves with the velocity `(i / 2π) Γ₁ (z₀ - z₁) / |z₀ - z₁|²`. -/
theorem velocity_fin_two_zero (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    velocity Γ z 0 = I / (2 * π) * (Γ 1 * (z 0 - z 1) / (‖z 0 - z 1‖ : ℂ) ^ 2) := by
  have h := RCLike.div_conj_eq_mul_div_norm_sq (Γ 1 : ℂ) (z 0 - z 1)
  rw [RCLike.ofReal_eq_complex_ofReal] at h
  simp [velocity_apply, ← h]

/-- The second of two vortices moves with the velocity `-(i / 2π) Γ₀ (z₀ - z₁) / |z₀ - z₁|²`. -/
theorem velocity_fin_two_one (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    velocity Γ z 1 = -(I / (2 * π) * (Γ 0 * (z 0 - z 1) / (‖z 0 - z 1‖ : ℂ) ^ 2)) := by
  have h := RCLike.div_conj_eq_mul_div_norm_sq (Γ 0 : ℂ) (z 0 - z 1)
  rw [RCLike.ofReal_eq_complex_ofReal] at h
  rw [← h, ← neg_sub (z 1) (z 0)]
  simp only [velocity_apply, Fin.sum_univ_two, sub_self, map_zero, div_zero, add_zero, map_neg,
    div_neg, mul_neg, neg_neg]

/-- Each vortex's speed is the absolute circulation of the other divided by `2πd`,
where `d` is the distance between them. -/
theorem norm_velocity_fin_two (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) (j : Fin 2) :
    ‖velocity Γ z j‖ = |Γ j.rev| / (2 * π * ‖z 0 - z 1‖) := by
  rw [velocity_eq_sum_biotSavartKernel, Fin.sum_univ_two]
  fin_cases j <;>
    simp [Orientation.norm_biotSavartKernel, norm_sub_rev (z 1), div_eq_mul_inv]

/-- Either vortex's velocity is perpendicular to the separation for arbitrary circulations. -/
theorem inner_velocity_fin_two_sub_eq_zero (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) (j : Fin 2) :
    ⟪velocity Γ z j, z 0 - z 1⟫ = 0 := by
  have hperp (γ : ℝ) (w : ℂ) : ⟪I / (2 * π) * ((γ : ℂ) * w / (‖w‖ : ℂ) ^ 2), w⟫ = 0 := by
    have heq : I / (2 * π) * ((γ : ℂ) * w / (‖w‖ : ℂ) ^ 2) =
        ((γ / (2 * π) / ‖w‖ ^ 2 : ℝ) : ℂ) * I * w := by
      push_cast
      ring
    rw [heq, real_inner_mul_self_left, re_ofReal_mul, I_re, mul_zero, zero_mul]
  fin_cases j
  · simp only [Fin.zero_eta, velocity_fin_two_zero, hperp]
  · simp only [Fin.mk_one, velocity_fin_two_one, inner_neg_left, hperp, neg_zero]

/-- The separation `w = z₀ - z₁` of two vortices satisfies
`w' = (i / 2π) (Γ₀ + Γ₁) w / |w|²`. -/
theorem IsSolutionOn.hasDerivWithinAt_sub (h : IsSolutionOn Γ z s) (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ z τ 0 - z τ 1)
      (I / (2 * π) * ((Γ 0 + Γ 1) * (z t 0 - z t 1) / (‖z t 0 - z t 1‖ : ℂ) ^ 2)) s t := by
  have hz := hasDerivWithinAt_pi.1 (h.hasDerivWithinAt t ht)
  refine ((hz 0).fun_sub (hz 1)).congr_deriv ?_
  rw [velocity_fin_two_zero, velocity_fin_two_one]
  ring

/-! ### The rotating pair -/

/-- The angular velocity `(Γ₀ + Γ₁) / (2π |z₀ - z₁|²)` of a pair of vortices. -/
def pairAngularVelocity (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) : ℝ :=
  (Γ 0 + Γ 1) / (2 * π * ‖z 0 - z 1‖ ^ 2)

theorem pairAngularVelocity_def (Γ : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    pairAngularVelocity Γ z = (Γ 0 + Γ 1) / (2 * π * ‖z 0 - z 1‖ ^ 2) :=
  (rfl)

/-- The rigid rotation of a pair of vortices about its centre of vorticity
`firstMoment Γ z₀ / (Γ₀ + Γ₁)`, with angular velocity `pairAngularVelocity Γ z₀`. The configuration
at time `t₀` is `z₀`. When `Γ₀ + Γ₁ ≠ 0` this is the motion of the vortices. -/
def rotatingPair (Γ : Fin 2 → ℝ) (z₀ : Fin 2 → ℂ) (t₀ t : ℝ) (j : Fin 2) : ℂ :=
  firstMoment Γ z₀ / (Γ 0 + Γ 1) + exp ((pairAngularVelocity Γ z₀ * (t - t₀) : ℝ) * I) *
    (z₀ j - firstMoment Γ z₀ / (Γ 0 + Γ 1))

theorem rotatingPair_apply (Γ : Fin 2 → ℝ) (z₀ : Fin 2 → ℂ) (t₀ t : ℝ) (j : Fin 2) :
    rotatingPair Γ z₀ t₀ t j = firstMoment Γ z₀ / (Γ 0 + Γ 1) +
      exp ((pairAngularVelocity Γ z₀ * (t - t₀) : ℝ) * I) *
        (z₀ j - firstMoment Γ z₀ / (Γ 0 + Γ 1)) :=
  (rfl)

@[simp]
theorem rotatingPair_self (Γ : Fin 2 → ℝ) (z₀ : Fin 2 → ℂ) (t₀ : ℝ) :
    rotatingPair Γ z₀ t₀ t₀ = z₀ := by
  ext j
  simp [rotatingPair_apply]

/-- At the configuration `z₀` the velocities are those of the rigid rotation about the centre of
vorticity. -/
private theorem velocity_eq_angularVelocity_mul (hΓ : Γ 0 + Γ 1 ≠ 0) (z₀ : Fin 2 → ℂ)
    (j : Fin 2) : velocity Γ z₀ j =
      pairAngularVelocity Γ z₀ * I * (z₀ j - firstMoment Γ z₀ / (Γ 0 + Γ 1)) := by
  have hΓ' : (Γ 0 + Γ 1 : ℂ) ≠ 0 := mod_cast hΓ
  have hc : (Γ 0 + Γ 1 : ℂ) * (z₀ j - firstMoment Γ z₀ / (Γ 0 + Γ 1)) =
      (Γ 0 + Γ 1) * z₀ j - (Γ 0 * z₀ 0 + Γ 1 * z₀ 1) := by
    rw [mul_sub, mul_div_cancel₀ _ hΓ', firstMoment_def, Fin.sum_univ_two]
  have hr : (pairAngularVelocity Γ z₀ : ℂ) * I * (z₀ j - firstMoment Γ z₀ / (Γ 0 + Γ 1)) =
      I / (2 * π) * (((Γ 0 + Γ 1) * z₀ j - (Γ 0 * z₀ 0 + Γ 1 * z₀ 1)) /
        (‖z₀ 0 - z₀ 1‖ : ℂ) ^ 2) := by
    rw [← hc, pairAngularVelocity_def]
    push_cast
    rw [div_eq_mul_inv, mul_inv, mul_inv]
    ring
  rw [hr]
  fin_cases j
  · simp only [Fin.zero_eta, velocity_fin_two_zero]
    ring
  · simp only [Fin.mk_one, velocity_fin_two_one]
    ring

/-- **The rotating pair.** Two vortices with `Γ₀ + Γ₁ ≠ 0` rotate rigidly about their centre of
vorticity with angular velocity `(Γ₀ + Γ₁) / (2π d²)`, where `d` is their distance, for all
times. -/
theorem isMaximalSolution_rotatingPair (hΓ : Γ 0 + Γ 1 ≠ 0) {z₀ : Fin 2 → ℂ} (hz₀ : Injective z₀)
    (t₀ : ℝ) : IsMaximalSolution Γ (rotatingPair Γ z₀ t₀) univ := by
  set c := firstMoment Γ z₀ / (Γ 0 + Γ 1) with hc
  set ω := pairAngularVelocity Γ z₀ with hω
  refine IsSolutionOn.isMaximalSolution ⟨fun t _ i j hij ↦ ?_, fun t _ ↦ ?_⟩
  · rw [rotatingPair_apply, rotatingPair_apply] at hij
    exact hz₀ (sub_left_injective (mul_left_cancel₀ (exp_ne_zero _) (add_left_cancel hij)))
  refine (hasDerivAt_pi.2 fun j ↦ ?_).hasDerivWithinAt
  -- The configuration at time `t` is the image of `z₀` under a rotation and a translation.
  set e := exp ((ω * (t - t₀) : ℝ) * I)
  have hrot : rotatingPair Γ z₀ t₀ t = fun j ↦ e * z₀ j + (c - e * c) := by
    ext j
    rw [rotatingPair_apply]
    ring
  have hconj : (conj e)⁻¹ = e := inv_conj_eq_self_of_norm_eq_one (norm_exp_ofReal_mul_I _)
  have hv : velocity Γ (rotatingPair Γ z₀ t₀ t) j = e * (ω * I) * (z₀ j - c) := by
    rw [hrot, velocity_add_const Γ (fun j ↦ e * z₀ j), velocity_const_mul]
    simp only [hconj, velocity_eq_angularVelocity_mul hΓ, ← hω, ← hc]
    ring
  have hexp : HasDerivAt (fun τ : ℝ ↦ ((ω * (τ - t₀) : ℝ) : ℂ) * I) (ω * I) t := by
    simpa using ((((hasDerivAt_id t).sub_const t₀).const_mul ω).ofReal_comp).mul_const I
  rw [hv]
  simp only [rotatingPair_apply]
  exact (hexp.cexp.mul_const (z₀ j - c)).const_add c

/-- Every solution with two vortices and `Γ₀ + Γ₁ ≠ 0` on an interval is a piece of a rigid rotation
about the centre of vorticity. -/
theorem IsSolutionOn.eq_rotatingPair (h : IsSolutionOn Γ z s) (hs : s.OrdConnected)
    (hΓ : Γ 0 + Γ 1 ≠ 0) (ht₀ : t₀ ∈ s) (ht : t ∈ s) : z t = rotatingPair Γ (z t₀) t₀ t :=
  ((isMaximalSolution_rotatingPair hΓ (h.injective t₀ ht₀) t₀).subset_and_eqOn h hs (mem_univ t₀)
    ht₀ (rotatingPair_self _ _ _).symm).2 ht

/-! ### The translating pair -/

/-- Two vortices with `Γ₀ + Γ₁ = 0` have the same velocity `-(i Γ₀ / 2π) w / |w|²`, where
`w = z₀ - z₁`. -/
theorem velocity_fin_two_of_add_eq_zero (hΓ : Γ 0 + Γ 1 = 0) (z : Fin 2 → ℂ) (j : Fin 2) :
    velocity Γ z j = -(I * Γ 0 / (2 * π) * ((z 0 - z 1) / (‖z 0 - z 1‖ : ℂ) ^ 2)) := by
  have hΓ' : (Γ 1 : ℂ) = -Γ 0 := mod_cast (neg_eq_of_add_eq_zero_right hΓ).symm
  fin_cases j
  · simp only [Fin.zero_eta, velocity_fin_two_zero, hΓ']
    ring
  · simp only [Fin.mk_one, velocity_fin_two_one]
    ring

/-- The speed `|Γ₀| / (2π d)` of a pair of vortices with `Γ₀ + Γ₁ = 0` at distance `d`. -/
theorem norm_velocity_fin_two_of_add_eq_zero (hΓ : Γ 0 + Γ 1 = 0) (z : Fin 2 → ℂ) (j : Fin 2) :
    ‖velocity Γ z j‖ = |Γ 0| / (2 * π * ‖z 0 - z 1‖) := by
  have hΓ' : |Γ 1| = |Γ 0| := by rw [← neg_eq_of_add_eq_zero_right hΓ, abs_neg]
  rw [norm_velocity_fin_two]
  fin_cases j <;> simp [hΓ']

/-- The uniform motion of a pair of vortices, each keeping the velocity that it has in the
configuration `z₀` at time `t₀`. When `Γ₀ + Γ₁ = 0` the two velocities are equal, and this
translation of the pair is the motion of the vortices. -/
def translatingPair (Γ : Fin 2 → ℝ) (z₀ : Fin 2 → ℂ) (t₀ t : ℝ) (j : Fin 2) : ℂ :=
  z₀ j + (t - t₀) • velocity Γ z₀ j

theorem translatingPair_apply (Γ : Fin 2 → ℝ) (z₀ : Fin 2 → ℂ) (t₀ t : ℝ) (j : Fin 2) :
    translatingPair Γ z₀ t₀ t j = z₀ j + (t - t₀) • velocity Γ z₀ j :=
  (rfl)

@[simp]
theorem translatingPair_self (Γ : Fin 2 → ℝ) (z₀ : Fin 2 → ℂ) (t₀ : ℝ) :
    translatingPair Γ z₀ t₀ t₀ = z₀ := by
  ext j
  simp [translatingPair_apply]

/-- **The translating pair.** Two vortices with `Γ₀ + Γ₁ = 0` move for all times along parallel
lines with the constant velocity `TauCeti.PointVortex.velocity_fin_two_of_add_eq_zero`. -/
theorem isMaximalSolution_translatingPair (hΓ : Γ 0 + Γ 1 = 0) {z₀ : Fin 2 → ℂ}
    (hz₀ : Injective z₀) (t₀ : ℝ) :
    IsMaximalSolution Γ (translatingPair Γ z₀ t₀) univ := by
  -- Both velocities are equal, so the motion is a translation of the whole configuration.
  have heq (t : ℝ) : translatingPair Γ z₀ t₀ t =
      fun j ↦ z₀ j + (t - t₀) • velocity Γ z₀ 0 := by
    ext j
    simp only [translatingPair_apply, velocity_fin_two_of_add_eq_zero hΓ]
  refine IsSolutionOn.isMaximalSolution ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [heq]
    exact (add_left_injective _).comp hz₀
  · rw [heq t, velocity_add_const]
    refine (hasDerivAt_pi.2 fun j ↦ ?_).hasDerivWithinAt
    simpa [translatingPair_apply] using
      (((hasDerivAt_id t).sub_const t₀).smul_const (velocity Γ z₀ j)).const_add (z₀ j)

/-- Every solution with two vortices and `Γ₀ + Γ₁ = 0` on an interval is a piece of a translation
with constant velocity. -/
theorem IsSolutionOn.eq_translatingPair (h : IsSolutionOn Γ z s) (hs : s.OrdConnected)
    (hΓ : Γ 0 + Γ 1 = 0) (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    z t = translatingPair Γ (z t₀) t₀ t :=
  ((isMaximalSolution_translatingPair hΓ (h.injective t₀ ht₀) t₀).subset_and_eqOn h hs (mem_univ t₀)
    ht₀ (translatingPair_self _ _ _).symm).2 ht

/-- The distance of two vortices is constant along a solution on an interval. -/
theorem IsSolutionOn.norm_sub_eq (h : IsSolutionOn Γ z s) (hs : s.OrdConnected) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : ‖z t 0 - z t 1‖ = ‖z t₀ 0 - z t₀ 1‖ := by
  by_cases hΓ : Γ 0 + Γ 1 = 0
  · rw [h.eq_translatingPair hs hΓ ht₀ ht]
    simp only [translatingPair_apply, velocity_fin_two_of_add_eq_zero hΓ,
      add_sub_add_right_eq_sub]
  · rw [h.eq_rotatingPair hs hΓ ht₀ ht, rotatingPair_apply, rotatingPair_apply,
      add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, norm_mul,
      norm_exp_ofReal_mul_I, one_mul]

end TauCeti.PointVortex
