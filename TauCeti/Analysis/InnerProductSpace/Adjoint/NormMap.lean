/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operators with the same pointwise norms

Two bounded operators `u v : H →L[ℂ] K` between complex inner product spaces satisfy
`‖u x‖ = ‖v x‖` for every `x` exactly when `u† ∘L u = v† ∘L v`
(`ContinuousLinearMap.norm_map_eq_iff_adjoint_comp_self_eq`). For `K = H` and `v = 1` this is
Mathlib's `ContinuousLinearMap.norm_map_iff_adjoint_comp_self` over `ℂ`. Over `ℂ` the quadratic
form `x ↦ ⟪(u† ∘L u) x, x⟫ = ‖u x‖ ^ 2` determines `u† ∘L u` by polarization, so the pointwise
norms of an operator determine `u† ∘L u`; for a partial isometry this is its initial projection.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Two operators between complex inner product spaces have the same pointwise norms exactly when
`u† ∘L u = v† ∘L v`. -/
theorem norm_map_eq_iff_adjoint_comp_self_eq (u v : H →L[ℂ] K) :
    (∀ x, ‖u x‖ = ‖v x‖) ↔ adjoint u ∘L u = adjoint v ∘L v := by
  -- The quadratic form of `w† ∘L w` is `x ↦ ‖w x‖ ^ 2`.
  have key : ∀ (w : H →L[ℂ] K) (x : H), ⟪(adjoint w ∘L w) x, x⟫_ℂ = (‖w x‖ : ℂ) ^ 2 :=
    fun w x => by
      rw [comp_apply, adjoint_inner_left]
      exact inner_self_eq_norm_sq_to_K _
  refine ⟨fun h ↦ coe_injective ((_root_.ext_inner_map _ _).1 fun x ↦ ?_), fun h x ↦ ?_⟩
  · simp only [coe_coe, key, h]
  · have hx := congrArg (fun T : H →L[ℂ] H ↦ ⟪T x, x⟫_ℂ) h
    simp only [key] at hx
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (mod_cast hx)

end ContinuousLinearMap
