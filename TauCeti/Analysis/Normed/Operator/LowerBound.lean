/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

/-!
# Lower bounds for continuous linear maps

An injective operator `D` with a continuous linear right inverse `Q` is bounded below, with constant
`‖Q‖`: the right inverse is then also a left inverse.

Lower bounds are also transferred by an approximate factorization.

Let `B : F →L[𝕜] E` and `π : E →L[𝕜] G` be continuous linear maps such that `π ∘ B` is bounded
below, `‖v‖ ≤ m ‖π (B v)‖`. If a vector `w` of `E` agrees with `B v` up to an error `c ‖v‖` that
is small, `m ‖π‖ c ≤ 1 / 2`, then `π` bounds `w` from below as well:
`‖w‖ ≤ (‖B‖ + c) (2 m) ‖π w‖`.

With `B` the derivative of an inverse chart and `w` a difference of two nearby points, this turns
a lower bound for `π` on a tangent space into a Lipschitz bound for a set that is a graph over
the target of `π`.

## Main results

* `ContinuousLinearMap.norm_le_opNorm_mul_norm_of_comp_eq_id_of_ker_eq_bot`: the lower bound of an
  injective operator with a right inverse.
* `TauCeti.norm_le_mul_norm_apply_of_norm_sub_le`: the transferred lower bound.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A lower bound transferred by an approximate factorization.** If `w` is `B v` up to an error
`c ‖v‖`, and `π` bounds `v` from below through `B`, `‖v‖ ≤ m ‖π (B v)‖`, with
`m ‖π‖ c ≤ 1 / 2`, then `π` bounds `w` from below: `‖w‖ ≤ (‖B‖ + c) (2 m) ‖π w‖`. -/
theorem norm_le_mul_norm_apply_of_norm_sub_le {B : F →L[𝕜] E} {π : E →L[𝕜] G} {c m : ℝ}
    (hc : 0 ≤ c) (hm0 : 0 ≤ m) (hmc : m * ‖π‖ * c ≤ 1 / 2) {w : E} {v : F}
    (hr : ‖w - B v‖ ≤ c * ‖v‖) (hv : ‖v‖ ≤ m * ‖π (B v)‖) :
    ‖w‖ ≤ (‖B‖ + c) * (2 * m) * ‖π w‖ := by
  -- The component of `v` seen by `π` controls it, up to the error.
  have hπr : ‖π (B v)‖ ≤ ‖π w‖ + ‖π‖ * (c * ‖v‖) := by
    have h₁ : π (B v) = π w - π (w - B v) := by
      rw [map_sub, sub_sub_cancel]
    rw [h₁]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hv' : ‖v‖ ≤ 2 * m * ‖π w‖ := by
    have h₂ : ‖v‖ ≤ m * ‖π w‖ + m * ‖π‖ * c * ‖v‖ := by
      calc ‖v‖ ≤ m * (‖π w‖ + ‖π‖ * (c * ‖v‖)) :=
            hv.trans (mul_le_mul_of_nonneg_left hπr hm0)
        _ = m * ‖π w‖ + m * ‖π‖ * c * ‖v‖ := by ring
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right hmc (norm_nonneg v)]
  calc ‖w‖ ≤ ‖B v‖ + c * ‖v‖ := by
        have := norm_le_insert' w (B v)
        linarith
    _ ≤ ‖B‖ * ‖v‖ + c * ‖v‖ := by gcongr; exact B.le_opNorm _
    _ = (‖B‖ + c) * ‖v‖ := by ring
    _ ≤ (‖B‖ + c) * (2 * m * ‖π w‖) := by gcongr
    _ = (‖B‖ + c) * (2 * m) * ‖π w‖ := by ring

end TauCeti

/-- **An injective operator with a right inverse is bounded below**: if `D ∘ Q = id` and `D` has
zero kernel, then `‖y‖ ≤ ‖Q‖ ‖D y‖`. -/
theorem ContinuousLinearMap.norm_le_opNorm_mul_norm_of_comp_eq_id_of_ker_eq_bot {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {D : E →L[𝕜] F} {Q : F →L[𝕜] E}
    (hQ : D.comp Q = ContinuousLinearMap.id 𝕜 F) (hD : D.ker = ⊥) (y : E) :
    ‖y‖ ≤ ‖Q‖ * ‖D y‖ := by
  have h : Function.LeftInverse Q D := Function.RightInverse.leftInverse_of_injective
    (fun z ↦ congr($hQ z)) (LinearMap.ker_eq_bot.1 hD)
  simpa only [h y] using Q.le_opNorm (D y)
