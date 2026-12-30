/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A bootstrap with an exponential weight

Estimates for differential equations often have the following form: from a bound
`φ σ ≤ M e^{-c (σ - s)} + Q` on `[s, τ]` one obtains a better bound at the final time `τ`, in which
`M` is replaced by `P + M / 2`. If `φ` is continuous, this improvement can be absorbed:
`TauCeti.le_two_mul_exp_add_of_forall_le` gives the bound with `M = 2 P`. For `c > 0` this is a
decay estimate; for `c < 0` it replaces Grönwall's inequality when `φ τ` is controlled by the
supremum of `φ` over the past.

## Proof

Take for `M` the maximum over `[s, t]` of `max (φ σ - Q) 0 · e^{c (σ - s)}` and apply the
hypothesis at a point where the maximum is attained. This gives `M ≤ P + M / 2`, that is
`M ≤ 2 P`.
-/

public section

open Real Set

namespace TauCeti

/-- **Bootstrap with an exponential weight.** Let `φ` be continuous on `[s, t]` and `P ≥ 0`.
Suppose that whenever `φ σ ≤ M e^{-c (σ - s)} + Q` on `[s, τ]`, with `M ≥ 0` and `τ ∈ [s, t]`, the
bound improves at `τ` to `φ τ ≤ (P + M / 2) e^{-c (τ - s)} + Q`. Then
`φ t ≤ 2 P e^{-c (t - s)} + Q`. The rate `c` may have either sign. -/
theorem le_two_mul_exp_add_of_forall_le {φ : ℝ → ℝ} {c P Q s t : ℝ} (hst : s ≤ t)
    (hφ : ContinuousOn φ (Icc s t)) (hP : 0 ≤ P)
    (h : ∀ τ ∈ Icc s t, ∀ M, 0 ≤ M → (∀ σ ∈ Icc s τ, φ σ ≤ M * exp (-c * (σ - s)) + Q) →
      φ τ ≤ (P + M / 2) * exp (-c * (τ - s)) + Q) :
    φ t ≤ 2 * P * exp (-c * (t - s)) + Q := by
  set w : ℝ → ℝ := fun σ ↦ max (φ σ - Q) 0 * exp (c * (σ - s)) with hw
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := w) (nonempty_Icc.2 hst)
    (((hφ.sub continuousOn_const).sup continuousOn_const).mul
      (by fun_prop : Continuous fun σ ↦ exp (c * (σ - s))).continuousOn)
  have hcancel (σ : ℝ) : exp (c * (σ - s)) * exp (-c * (σ - s)) = 1 := by
    rw [← exp_add, show c * (σ - s) + -c * (σ - s) = 0 by ring, exp_zero]
  have hM : 0 ≤ w τ := mul_nonneg (le_max_right _ _) (exp_pos _).le
  have hφM : ∀ σ ∈ Icc s t, φ σ ≤ w τ * exp (-c * (σ - s)) + Q := by
    intro σ hσ
    have h₁ : φ σ - Q ≤ w σ * exp (-c * (σ - s)) := by
      rw [hw, mul_assoc, hcancel, mul_one]
      exact le_max_left _ _
    have h₂ : w σ ≤ w τ := hmax hσ
    linarith [mul_le_mul_of_nonneg_right h₂ (exp_pos (-c * (σ - s))).le]
  have key := h τ hτ (w τ) hM fun σ hσ ↦ hφM σ ⟨hσ.1, hσ.2.trans hτ.2⟩
  -- `M = w τ` is the maximum of `max (φ σ - Q) 0 e^{c (σ - s)}` on `[s, t]`; at the point `τ`
  -- where it is attained, `key` gives `M ≤ P + M / 2`.
  have hMle : w τ ≤ P + w τ / 2 := by
    have hwτ : w τ = max (φ τ - Q) 0 * exp (c * (τ - s)) := rfl
    rcases le_total (φ τ - Q) 0 with h | h
    · rw [hwτ, max_eq_right h, zero_mul]
      positivity
    · calc w τ = (φ τ - Q) * exp (c * (τ - s)) := by rw [hwτ, max_eq_left h]
        _ ≤ (P + w τ / 2) * exp (-c * (τ - s)) * exp (c * (τ - s)) := by
            gcongr
            linarith
        _ = P + w τ / 2 := by rw [mul_assoc, mul_comm (exp _), hcancel, mul_one]
  calc φ t ≤ w τ * exp (-c * (t - s)) + Q := hφM t ⟨hst, le_rfl⟩
    _ ≤ 2 * P * exp (-c * (t - s)) + Q := by gcongr; linarith

end TauCeti
