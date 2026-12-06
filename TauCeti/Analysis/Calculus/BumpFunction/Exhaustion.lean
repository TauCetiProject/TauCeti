/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth cutoffs exhausting a space

Whole-space estimates are often proved for compactly supported functions first and then passed to
general functions by multiplying with cutoffs that equal one on larger and larger balls. The error
terms are controlled by the gradients of the cutoffs, so the cutoffs should have gradients tending
to zero. In a proper real inner product space there are smooth compactly supported cutoffs `ψ k`
with values in `[0, 1]` and `‖∇ψ k‖ ≤ c / (k + 1)` which equal one at every point for all large `k`
(`TauCeti.exists_seq_contDiff_cutoff_eventually_eq_one`). They are the cutoffs of
`TauCeti.exists_forall_contDiff_cutoff_ball` between the balls of radii `k + 1` and `2 (k + 1)`.
-/

public section

open Filter Set

open scoped ContDiff Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- **Smooth cutoffs exhausting the space.** There are smooth compactly supported functions `ψ k`
with values in `[0, 1]` and gradient at most `c / (k + 1)` which equal one at every point for all
large `k`. -/
theorem exists_seq_contDiff_cutoff_eventually_eq_one :
    ∃ (c : ℝ) (ψ : ℕ → E → ℝ), (∀ k, ContDiff ℝ ∞ (ψ k)) ∧ (∀ k, HasCompactSupport (ψ k)) ∧
      (∀ k x, ψ k x ∈ Icc 0 1) ∧ (∀ k x, ‖∇ (ψ k) x‖ ≤ c / (k + 1)) ∧
      ∀ x, ∀ᶠ k in atTop, ψ k x = 1 := by
  obtain ⟨c, -, hcut⟩ := exists_forall_contDiff_cutoff_ball (E := E)
  -- `ψ k` equals one on `closedBall 0 (k + 1)` and is supported in `ball 0 (2 (k + 1))`.
  choose ψ hψ hψc hψr hψ1 _ hψg using fun k : ℕ =>
    hcut (0 : E) (by positivity : (0 : ℝ) ≤ k + 1) (by linarith : (k : ℝ) + 1 < 2 * (k + 1))
  refine ⟨c, ψ, hψ, hψc, fun k x => hψr k ⟨x, rfl⟩, fun k x => ?_, fun x => ?_⟩
  · simpa [show 2 * ((k : ℝ) + 1) - (k + 1) = k + 1 by ring] using hψg k x
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with k hk
    exact hψ1 k (by simpa using hk.trans (le_add_of_nonneg_right zero_le_one))

end TauCeti
