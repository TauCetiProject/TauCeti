/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

/-!
# The quantization depends continuously on the symbol

For a fixed Schwartz function `u` and a fixed position `x`, the value `Op(a) u (x)` of the
quantization is a continuous function of the symbol `a` of order `m`, for the topology of the best
constants in the symbol estimates (`TauCeti.Symbol.continuous_quantizeSchwartzValue_apply`). It is
bounded by the seminorm `p_{{x},∅,∅}(a)` times a constant depending on `u` and `m`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.6.
-/

public section

open MeasureTheory
open scoped SchwartzMap Real FourierTransform

namespace TauCeti.Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- The value `Op(a) u (x)` depends continuously on the symbol `a` of order `m`. -/
theorem continuous_quantizeSchwartzValue_apply (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    Continuous fun a : Symbol n V W m ↦ quantizeSchwartzValue a.coefficient u x := by
  set C := ∫ ζ, (1 + ‖(2 * π) • ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖
  let q := Symbol.seminorm (V := V) (W := W) (m := m) {x} [] []
  have hq : Continuous q := by simpa using withSeminorms.continuous_seminorm ({x}, [], [])
  refine continuous_iff_continuousAt.2 fun b ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun a ↦ q (a - b) * C) (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) ?_
  · -- `Op(a) u (x) - Op(b) u (x) = Op(a - b) u (x)`.
    have h := quantizeSchwartzValue_coefficient_add (a - b) b u x
    rw [← coefficient_add, sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
    exact norm_quantizeSchwartzValue_le
      (fun ξ ↦ norm_coefficient_le_seminorm {x} (a - b) rfl ξ) u
  · simpa using ((hq.comp (continuous_id.sub (continuous_const (y := b)))).mul_const C).tendsto b

end TauCeti.Symbol
