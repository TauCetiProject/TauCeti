/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct

/-!
# The subdifferential of the norm

On a real normed space `V`, let `0 ≤ r` and `a : V`. A continuous linear functional `u` is a
subgradient of the cone `x ↦ r * ‖x - a‖` at `x` exactly when `‖u‖ ≤ r` and
`u (x - a) = r * ‖x - a‖`. For `r = 1` and `a = 0` this computes the subdifferential of the norm: at
a point `x` with `‖x‖ ≠ 0` it is the set of dual unit vectors norming `x`, and at `0` it is the
closed unit ball of the dual space.

On a real inner product space, the only subgradient of the cone at `x ≠ a` is
`(r / ‖x - a‖) • (x - a)`; in particular the only subgradient of the norm at `x ≠ 0` is `x / ‖x‖`.

## Main results

* `TauCeti.mem_subdifferential_topDualPairing_mul_norm_sub_iff`: the subgradients of the cone
  `x ↦ r * ‖x - a‖` on a normed space.
* `TauCeti.mem_subdifferential_norm_iff`: the subgradients of the norm at any point.
* `TauCeti.mem_subdifferential_norm_iff_of_norm_ne_zero`: the subgradients of the norm at `x` with
  `‖x‖ ≠ 0` are the functionals of norm one with `u x = ‖x‖`.
* `TauCeti.subdifferential_norm_zero`: the subdifferential of the norm at `0`.
* `TauCeti.mem_subdifferential_mul_norm_sub_iff`, `TauCeti.subdifferential_mul_norm_sub_self` and
  `TauCeti.subdifferential_mul_norm_sub_of_ne`: the subdifferential of the cone on an inner product
  space.
* `TauCeti.subdifferential_innerₗ_norm`: on an inner product space, `x / ‖x‖` is the only
  subgradient of the norm at `x ≠ 0`.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Grundlehren der mathematischen Wissenschaften 305, Springer 1993, Chapter VI.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace TauCeti

section NormedSpace

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {r : ℝ} {a x : V}
  {u : StrongDual ℝ V}

/-- **The subdifferential of a cone.** For `0 ≤ r`, a continuous linear functional `u` is a
subgradient of `x ↦ r * ‖x - a‖` at `x` exactly when `‖u‖ ≤ r` and `u (x - a) = r * ‖x - a‖`. -/
theorem mem_subdifferential_topDualPairing_mul_norm_sub_iff (hr : 0 ≤ r) :
    u ∈ subdifferential (topDualPairing ℝ V).flip (fun v ↦ ((r * ‖v - a‖ : ℝ) : EReal)) x ↔
      ‖u‖ ≤ r ∧ u (x - a) = r * ‖x - a‖ := by
  rw [mem_subdifferential_coe_iff]
  simp only [LinearMap.flip_apply, topDualPairing_apply]
  constructor
  · intro h
    -- Test the subgradient inequality at the vertex `a` and at `x + (x - a)`.
    have hge : r * ‖x - a‖ ≤ u (x - a) := by
      have ha := h a
      rw [sub_self, norm_zero, mul_zero, ← neg_sub x a, map_neg] at ha
      linarith
    have hle : u (x - a) ≤ r * ‖x - a‖ := by
      have hx := h (x + (x - a))
      rw [add_sub_cancel_left, add_sub_right_comm] at hx
      linarith [mul_le_mul_of_nonneg_left (norm_add_le (x - a) (x - a)) hr]
    have hu (z : V) : u z ≤ r * ‖z‖ := by
      have hz := h (z + a)
      rw [add_sub_cancel_right, show z + a - x = z - (x - a) by abel, map_sub] at hz
      linarith
    refine ⟨u.opNorm_le_bound hr fun z ↦ abs_le.2 ⟨?_, hu z⟩, hle.antisymm hge⟩
    have hz := hu (-z)
    rw [map_neg, norm_neg] at hz
    exact neg_le.1 hz
  · rintro ⟨hu, hux⟩ v
    have hv : u (v - a) ≤ r * ‖v - a‖ := (le_abs_self _).trans (u.le_of_opNorm_le hu _)
    rwa [← hux, ← map_add, sub_add_sub_cancel']

/-- A continuous linear functional `u` is a subgradient of the norm at `x` exactly when `‖u‖ ≤ 1`
and `u x = ‖x‖`. -/
theorem mem_subdifferential_norm_iff :
    u ∈ subdifferential (topDualPairing ℝ V).flip (fun v ↦ (‖v‖ : EReal)) x ↔
      ‖u‖ ≤ 1 ∧ u x = ‖x‖ := by
  simpa only [one_mul, sub_zero] using
    mem_subdifferential_topDualPairing_mul_norm_sub_iff (V := V) (a := 0) (x := x) (u := u)
      zero_le_one

/-- At a point `x` with `‖x‖ ≠ 0`, the subgradients of the norm are the continuous linear
functionals of norm one that take the value `‖x‖` at `x`. -/
theorem mem_subdifferential_norm_iff_of_norm_ne_zero (hx : ‖x‖ ≠ 0) :
    u ∈ subdifferential (topDualPairing ℝ V).flip (fun v ↦ (‖v‖ : EReal)) x ↔
      ‖u‖ = 1 ∧ u x = ‖x‖ := by
  rw [mem_subdifferential_norm_iff]
  refine and_congr_left fun hux ↦ ⟨fun h ↦ h.antisymm ?_, le_of_eq⟩
  have h : 1 * ‖x‖ ≤ ‖u‖ * ‖x‖ := by
    rw [one_mul]
    exact hux.symm.le.trans ((le_abs_self _).trans (u.le_opNorm x))
  exact le_of_mul_le_mul_right h ((norm_nonneg x).lt_of_ne' hx)

/-- The subdifferential of the norm at the origin is the closed unit ball of the dual space. -/
@[simp]
theorem subdifferential_norm_zero :
    subdifferential (topDualPairing ℝ V).flip (fun v ↦ (‖v‖ : EReal)) 0 = closedBall 0 1 := by
  ext u
  rw [mem_subdifferential_norm_iff, map_zero, norm_zero, mem_closedBall_zero_iff]
  exact and_iff_left rfl

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} {a x y : E}

/-- **The subdifferential of a cone on an inner product space.** For `0 ≤ r`, `y` is a subgradient
of `x ↦ r * ‖x - a‖` at `x` exactly when `‖y‖ ≤ r` and `⟪x - a, y⟫ = r * ‖x - a‖`. -/
theorem mem_subdifferential_mul_norm_sub_iff (hr : 0 ≤ r) :
    y ∈ subdifferential (innerₗ E) (fun x => ((r * ‖x - a‖ : ℝ) : EReal)) x ↔
      ‖y‖ ≤ r ∧ ⟪x - a, y⟫ = r * ‖x - a‖ := by
  rw [mem_subdifferential_innerₗ_iff, mem_subdifferential_topDualPairing_mul_norm_sub_iff hr,
    innerSL_apply_norm, innerSL_apply_apply, real_inner_comm]

/-- At its vertex, the subdifferential of the cone `x ↦ r * ‖x - a‖` is the closed ball of radius
`r`. -/
theorem subdifferential_mul_norm_sub_self (hr : 0 ≤ r) (a : E) :
    subdifferential (innerₗ E) (fun x => ((r * ‖x - a‖ : ℝ) : EReal)) a = closedBall 0 r := by
  ext y
  rw [mem_subdifferential_mul_norm_sub_iff hr]
  simp

/-- Away from its vertex, the subdifferential of the cone `x ↦ r * ‖x - a‖` is the single point
`(r / ‖x - a‖) • (x - a)`. -/
theorem subdifferential_mul_norm_sub_of_ne (hr : 0 ≤ r) (hx : x ≠ a) :
    subdifferential (innerₗ E) (fun x => ((r * ‖x - a‖ : ℝ) : EReal)) x =
      {(r / ‖x - a‖) • (x - a)} := by
  have hd : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  ext y
  rw [mem_subdifferential_mul_norm_sub_iff hr, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hxy⟩
    -- Equality in the Cauchy–Schwarz inequality `⟪x - a, y⟫ ≤ ‖x - a‖ * ‖y‖ ≤ ‖x - a‖ * r`.
    have h₁ := real_inner_le_norm (x - a) y
    have hny : ‖y‖ = r := le_antisymm hy (le_of_mul_le_mul_left (by linarith) hd)
    have h₂ := inner_eq_norm_mul_iff_real.1 (hxy.trans (by rw [hny, mul_comm]))
    rw [hny] at h₂
    rw [div_eq_inv_mul, mul_smul, h₂, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  · rintro rfl
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hd.le), div_mul_cancel₀ _ hd.ne',
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    refine ⟨le_rfl, ?_⟩
    field_simp

/-- Every subgradient of the cone `x ↦ r * ‖x - a‖` away from its vertex has norm `r`. -/
theorem norm_eq_of_mem_subdifferential_mul_norm_sub (hr : 0 ≤ r) (hx : x ≠ a)
    (hy : y ∈ subdifferential (innerₗ E) (fun x => ((r * ‖x - a‖ : ℝ) : EReal)) x) :
    ‖y‖ = r := by
  have hd : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [subdifferential_mul_norm_sub_of_ne hr hx, mem_singleton_iff] at hy
  rw [hy, norm_smul, Real.norm_of_nonneg (div_nonneg hr hd.le), div_mul_cancel₀ _ hd.ne']

/-- On a real inner product space, the only subgradient of the norm at `x ≠ 0` is `x / ‖x‖`. -/
theorem subdifferential_innerₗ_norm (hx : x ≠ 0) :
    subdifferential (innerₗ E) (fun v ↦ (‖v‖ : EReal)) x = {‖x‖⁻¹ • x} := by
  simpa only [one_mul, sub_zero, one_div] using subdifferential_mul_norm_sub_of_ne zero_le_one hx

end InnerProductSpace

end TauCeti
