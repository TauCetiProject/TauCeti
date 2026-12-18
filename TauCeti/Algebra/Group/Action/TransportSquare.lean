/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# Commuting transport squares

A transport square commutes if composing its steps in either order gives the same value.
For group-valued transport, this condition is invariant under changes of frame at the vertices.
-/

public section

namespace TauCeti

variable {H : Type*}

/-- The discrete zero-curvature equation for two composable steps in either order. -/
def TransportSquare [Mul H] (Bi Bj BjAfterI BiAfterJ : H) : Prop :=
  BjAfterI * Bi = BiAfterJ * Bj

/-- A transport square commutes exactly when its two composite transports agree. -/
theorem transportSquare_iff [Mul H] {Bi Bj BjAfterI BiAfterJ : H} :
    TransportSquare Bi Bj BjAfterI BiAfterJ ↔ BjAfterI * Bi = BiAfterJ * Bj :=
  Iff.rfl

/-- Vertex-dependent gauges preserve the `TransportSquare` zero-curvature condition for commuting
steps. -/
theorem transportSquare_gauge_iff {τ : Type*} [Group H] (γ : τ → H)
    (Tᵢ Tⱼ : τ → τ) (Bᵢ Bⱼ : τ → H) (t : τ) (hcomm : Tᵢ (Tⱼ t) = Tⱼ (Tᵢ t)) :
    TransportSquare (γ (Tᵢ t) * Bᵢ t * (γ t)⁻¹) (γ (Tⱼ t) * Bⱼ t * (γ t)⁻¹)
        (γ (Tⱼ (Tᵢ t)) * Bⱼ (Tᵢ t) * (γ (Tᵢ t))⁻¹)
        (γ (Tᵢ (Tⱼ t)) * Bᵢ (Tⱼ t) * (γ (Tⱼ t))⁻¹) ↔
      TransportSquare (Bᵢ t) (Bⱼ t) (Bⱼ (Tᵢ t)) (Bᵢ (Tⱼ t)) := by
  simp only [transportSquare_iff, mul_assoc, inv_mul_cancel_left, hcomm]
  refine ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun M ↦ (γ (Tⱼ (Tᵢ t)))⁻¹ * M * γ t) h,
    fun h ↦ by rw [← mul_assoc _ _ (γ t)⁻¹, h, mul_assoc]⟩

end TauCeti
