/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Reliability bounds for embedded ODE indicators

The `embeddedIndicator` is the difference of the higher- and lower-order trial outputs.
With local errors measured as exact endpoint minus trial output,
`embeddedError_sub_indicator_eq_highError` states that subtracting the indicator from
the lower-order local error gives the higher-order local error.
Using Mathlib's reverse triangle inequality,
`norm_embeddedError_sub_indicator_le_norm_highError` and
`norm_embeddedError_bounds_of_highError_bound` bound the lower-order error norm
in terms of the indicator and the higher-order error.

For the use of embedded differences in step-size control, see Endre Süli,
*B6.1 Numerical Solution of Differential Equations I: Initial-value problems*, §5.
-/

public section

namespace TauCeti

/-- The signed `embeddedIndicator` of two trial outputs is the higher-order output
minus the lower-order output. -/
def embeddedIndicator {E : Type*} [Sub E] (low high : E) : E :=
  high - low

/-- Compute the `embeddedIndicator` directly from the two trial outputs. -/
@[simp]
theorem embeddedIndicator_def {E : Type*} [Sub E] (low high : E) :
    embeddedIndicator low high = high - low := by
  rw [embeddedIndicator]

/-- Subtracting the `embeddedIndicator` from the lower-order local error
leaves the higher-order local error, when both errors use the same exact endpoint. -/
theorem embeddedError_sub_indicator_eq_highError {E : Type*} [AddGroup E]
    (endpoint low high : E) :
    (endpoint - low) - embeddedIndicator low high = endpoint - high := by
  rw [embeddedIndicator_def, sub_sub_sub_cancel_right]

/-- The absolute difference between the lower-order error norm and the
`embeddedIndicator` norm is at most the higher-order error norm. -/
theorem norm_embeddedError_sub_indicator_le_norm_highError {E : Type*} [SeminormedAddGroup E]
    (endpoint low high : E) :
    |‖endpoint - low‖ - ‖embeddedIndicator low high‖| ≤ ‖endpoint - high‖ := by
  have hcancel : (endpoint - low) - embeddedIndicator low high = endpoint - high :=
    embeddedError_sub_indicator_eq_highError endpoint low high
  rw [← hcancel]
  simpa only [norm_neg, neg_neg, ← sub_eq_add_neg] using
    abs_norm_sub_norm_le_norm_neg_add (-(endpoint - low)) (-embeddedIndicator low high)

/-- A bound on the higher-order local error gives lower and upper bounds on the
lower-order local error norm, centered at the `embeddedIndicator` norm. -/
theorem norm_embeddedError_bounds_of_highError_bound {E : Type*} [SeminormedAddGroup E]
    {endpoint low high : E} {bound : ℝ} (h : ‖endpoint - high‖ ≤ bound) :
    ‖embeddedIndicator low high‖ - bound ≤ ‖endpoint - low‖ ∧
      ‖endpoint - low‖ ≤ ‖embeddedIndicator low high‖ + bound := by
  have habs : |‖endpoint - low‖ - ‖embeddedIndicator low high‖| ≤ bound :=
    (norm_embeddedError_sub_indicator_le_norm_highError endpoint low high).trans h
  obtain ⟨hupper, hlower⟩ := abs_sub_le_iff.mp habs
  exact ⟨sub_le_comm.mp hlower, sub_le_iff_le_add'.mp hupper⟩

end TauCeti
