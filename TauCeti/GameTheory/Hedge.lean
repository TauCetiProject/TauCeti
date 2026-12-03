/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field

/-!
# Hedge

`TauCeti.hedge` is the exponential-weights `TauCeti.OnlineAlgorithm` for maximizing payoffs.
`TauCeti.hedge_play` and `TauCeti.hedge_play_apply` express its plays in terms of the cumulative
payoffs, and `TauCeti.hedge_play_mem_simplex` shows they are mixed strategies when there is an
action to play.

## References

* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences **55** (1997), 119–139,
  Section 2.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Hedge with learning rate `η` weights each action by the exponential of `η` times its
cumulative payoff in `history`, then divides by the total weight. -/
noncomputable def hedge (η : ℝ) : OnlineAlgorithm ι := fun t history a ↦
  Real.exp (η * ∑ s : Fin t, history s a) /
    ∑ b : ι, Real.exp (η * ∑ s : Fin t, history s b)

/-- Hedge assigns each action its normalized exponential weight for any payoff history. -/
@[simp]
theorem hedge_apply (η : ℝ) (t : ℕ) (history : Fin t → ι → ℝ) (a : ι) :
    hedge η t history a =
      Real.exp (η * ∑ s : Fin t, history s a) /
        ∑ b : ι, Real.exp (η * ∑ s : Fin t, history s b) := by
  rfl

/-- At time `t`, Hedge with rate `η` normalizes exponential weights computed from precisely the
payoffs `u s` with `s < t`. -/
theorem hedge_play (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    (hedge η).play u t = fun a ↦
      Real.exp (η * ∑ s ∈ range t, u s a) /
        ∑ b : ι, Real.exp (η * ∑ s ∈ range t, u s b) := by
  funext a
  have hsum (b : ι) : (∑ s : Fin t, u s b) = ∑ s ∈ range t, u s b :=
    Fin.sum_univ_eq_sum_range (fun s ↦ u s b) t
  rw [OnlineAlgorithm.play_def]
  simp only [hedge_apply, hsum]

/-- The probability with which Hedge plays `a` at time `t` is its exponential weight divided by
the sum of the weights of all actions. -/
@[simp]
theorem hedge_play_apply (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    (hedge η).play u t a =
      Real.exp (η * ∑ s ∈ range t, u s a) /
        ∑ b : ι, Real.exp (η * ∑ s ∈ range t, u s b) := by
  exact congrFun (hedge_play η u t) a

/-- For a nonempty action type, Hedge's play at time `t` is a point of the probability simplex. -/
theorem hedge_play_mem_simplex [Nonempty ι] (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    (hedge η).play u t ∈ simplex ι := by
  have htotal : 0 < ∑ b : ι, Real.exp (η * ∑ s ∈ range t, u s b) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  rw [mem_simplex_iff]
  simp only [hedge_play_apply]
  exact ⟨fun _ ↦ div_nonneg (Real.exp_pos _).le htotal.le,
    (sum_div _ _ _).symm.trans (div_self htotal.ne')⟩

end TauCeti
