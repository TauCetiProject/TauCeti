/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Subdifferential of half the squared norm

On a real inner product space, the unique subgradient of `½ ‖·‖²` at `u` is `innerSL ℝ u`.
The statements also apply to seminormed spaces and require no completeness.

## Main results

* `TauCeti.innerSL_mem_subdifferential_half_sq_norm`: the inner product with `u` is a subgradient.
* `TauCeti.mem_subdifferential_half_sq_norm_iff`: every subgradient is that functional.

## References

* M. Benning and M. Burger, *Modern regularization methods for inverse problems*, Acta Numerica
  27 (2018), Example 5.16, p. 36.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The functional `⟪u, ·⟫` is a subgradient of `½ ‖·‖²` at `u`. -/
theorem innerSL_mem_subdifferential_half_sq_norm (u : H) :
    innerSL ℝ u ∈
      subdifferential (topDualPairing ℝ H).flip (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u := by
  rw [mem_subdifferential_coe_iff]
  intro x
  rw [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply]
  have h := norm_sub_sq_real x u
  have h' := sq_nonneg ‖x - u‖
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

/-- **The quadratic case**: on a real inner product space the only subgradient of `½ ‖·‖²` at
`u` is the functional `⟪u, ·⟫`. -/
theorem mem_subdifferential_half_sq_norm_iff {u : H} {p : StrongDual ℝ H} :
    p ∈ subdifferential (topDualPairing ℝ H).flip (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) u ↔
      p = innerSL ℝ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ innerSL_mem_subdifferential_half_sq_norm u⟩
  have key (w : H) : p w ≤ ⟪u, w⟫_ℝ := by
    refine le_of_forall_mem_Ioc_mul_le (C := ‖w‖ ^ 2 / 2) one_pos fun t ht ↦ ?_
    have hw := (mem_subdifferential_coe_iff _ _).mp h (u + t • w)
    rw [LinearMap.flip_apply, topDualPairing_apply, add_sub_cancel_left, map_smul, smul_eq_mul,
      norm_add_smul_sq_real_inner] at hw
    exact le_of_mul_le_mul_left (by linarith :
      t * p w ≤ t * (⟪u, w⟫_ℝ + t * (‖w‖ ^ 2 / 2))) ht.1
  ext w
  have h1 := key w
  have h2 := key (-w)
  rw [map_neg, inner_neg_right] at h2
  rw [innerSL_apply_apply]
  linarith

end TauCeti
