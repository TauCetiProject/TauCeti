/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.GameTheory.Hedge
import TauCeti.Analysis.MeanInequalities.LogSum

/-!
# Hedge is follow the regularized leader with the entropic regularizer

On the probability simplex `TauCeti.simplex ι` of a finite type `ι`, follow the regularized
leader with the negative entropy `q ↦ ∑ a, q a * log (q a)` as regularizer, the step `η` and the
linear losses `q ↦ g s ⬝ᵥ q` plays at round `t` a minimizer over the simplex of

`entropicObjective η g t q = ∑ a, q a * log (q a) + η * ∑_{s < t} g s ⬝ᵥ q`.

This file shows that this minimizer is unique and is the strategy that Hedge,
`TauCeti.hedge η`, plays at round `t` against the payoffs `-g`: the exponential weights
`exp (-(η * ∑_{s < t} g s a))` normalized by their sum `Z`. The minimum value is `-log Z`, the
negative of the convex conjugate of the negative entropy on the simplex evaluated at
`-η * ∑_{s < t} g s`. So the iterates of follow the regularized leader with this regularizer are
the strategies of Hedge, which maximizes payoffs, run on the negated losses.

The lower bound is the log-sum inequality `TauCeti.sum_mul_log_div_le` for the weights `q a`
against the exponential weights, and its equality case `TauCeti.sum_mul_log_div_eq_iff` forces
`q` to be proportional to the exponential weights, hence equal to the Hedge strategy.

## Main definitions

* `TauCeti.OnlineConvexOptimization.entropicObjective η g t`: the objective of follow the
  regularized leader at round `t` with the negative entropy as regularizer.

## Main results

* `TauCeti.OnlineConvexOptimization.neg_log_sum_exp_le_entropicObjective`: on the simplex the
  objective is at least `-log ∑ a, exp (-(η * ∑_{s < t} g s a))`.
* `TauCeti.OnlineConvexOptimization.entropicObjective_hedge_play_neg`: the Hedge strategy against
  the payoffs `-g` attains this value.
* `TauCeti.OnlineConvexOptimization.hedge_play_neg_isMinOn_entropicObjective`: so it minimizes the
  objective over the simplex.
* `TauCeti.OnlineConvexOptimization.isMinOn_entropicObjective_iff`: it is the only minimizer.

## References

* F. Orabona, *A modern introduction to online learning*, arXiv:1912.13213, Section 6.6,
  equation (6.11) and the conjugate of the negative entropy on the simplex, and Section 7.5, for
  the exponential weights as follow the regularized leader.
* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences **55** (1997), 119–139.
-/

public section

open Finset Matrix Real

namespace TauCeti.OnlineConvexOptimization

variable {ι : Type*} [Fintype ι]

/-- The objective of follow the regularized leader on the simplex at round `t` with the negative
entropy as regularizer, the step `η` and the loss vectors `g`:
`∑ a, q a * log (q a) + η * ∑_{s < t} g s ⬝ᵥ q`. -/
noncomputable def entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) : ℝ :=
  ∑ a, q a * log (q a) + η * ∑ s ∈ range t, g s ⬝ᵥ q

/-- The defining formula of `entropicObjective`. -/
theorem entropicObjective_def (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) :
    entropicObjective η g t q = ∑ a, q a * log (q a) + η * ∑ s ∈ range t, g s ⬝ᵥ q :=
  (rfl)

/-- The objective as a single sum over the actions, with the scaled cumulative losses
`η * ∑_{s < t} g s a`. -/
private theorem entropicObjective_eq_sum (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) :
    entropicObjective η g t q =
      ∑ a, q a * (log (q a) + η * ∑ s ∈ range t, g s a) := by
  simp only [entropicObjective_def, dotProduct, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := range t)]
  congr 1
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun s _ ↦ by ring

/-- The strategy of Hedge against the payoffs `-g` in terms of the cumulative losses. -/
private theorem hedge_play_neg_apply (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    (hedge η).play (fun s ↦ -g s) t a =
      exp (-(η * ∑ s ∈ range t, g s a)) / ∑ b, exp (-(η * ∑ s ∈ range t, g s b)) := by
  simp [hedge_play_apply, sum_neg_distrib]

/-- The log-sum inequality for a point `q` of the simplex against the exponential weights
`exp (-(η * ∑_{s < t} g s a))`: its left side is `-log` of their sum and its right side is the
objective. -/
private theorem log_sum_inequality_eq (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ}
    (hq : q ∈ simplex ι) :
    ((∑ a, q a) * log ((∑ a, q a) / ∑ a, exp (-(η * ∑ s ∈ range t, g s a))) =
        -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a)))) ∧
      ∑ a, q a * log (q a / exp (-(η * ∑ s ∈ range t, g s a))) = entropicObjective η g t q := by
  rw [mem_simplex_iff] at hq
  refine ⟨by rw [hq.2, one_mul, one_div, log_inv], ?_⟩
  -- Termwise, `x * log (x / exp (-c)) = x * (log x + c)`; a zero weight gives `0` on both sides.
  have hterm (x c : ℝ) : x * log (x / exp (-c)) = x * (log x + c) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [log_div hx (exp_ne_zero _), log_exp, sub_neg_eq_add]
  simp only [hterm, entropicObjective_eq_sum]

/-- On the simplex, the objective of follow the regularized leader with the negative entropy is
at least `-log ∑ a, exp (-(η * ∑_{s < t} g s a))`. -/
theorem neg_log_sum_exp_le_entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ}
    (hq : q ∈ simplex ι) :
    -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a))) ≤ entropicObjective η g t q := by
  obtain ⟨hl, hr⟩ := log_sum_inequality_eq η g t hq
  rw [← hl, ← hr]
  exact sum_mul_log_div_le (fun a _ ↦ (mem_simplex_iff.1 hq).1 a) fun a _ ↦ exp_pos _

/-- The equality case of the log-sum inequality on the simplex: the objective takes the value
`-log ∑ a, exp (-(η * ∑_{s < t} g s a))` exactly when `q` is proportional to the exponential
weights. -/
private theorem entropicObjective_eq_neg_log_sum_exp_iff_exists (η : ℝ) (g : ℕ → ι → ℝ)
    (t : ℕ) {q : ι → ℝ} (hq : q ∈ simplex ι) :
    entropicObjective η g t q = -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a))) ↔
      ∃ c : ℝ, ∀ a, q a = c * exp (-(η * ∑ s ∈ range t, g s a)) := by
  obtain ⟨hl, hr⟩ := log_sum_inequality_eq η g t hq
  rw [← hl, ← hr, eq_comm, sum_mul_log_div_eq_iff (fun a _ ↦ (mem_simplex_iff.1 hq).1 a)
    fun a _ ↦ exp_pos _]
  simp only [mem_univ, forall_const]

/-- The strategy that Hedge plays at round `t` against the payoffs `-g` attains the value
`-log ∑ a, exp (-(η * ∑_{s < t} g s a))` of the objective. -/
theorem entropicObjective_hedge_play_neg (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    entropicObjective η g t ((hedge η).play (fun s ↦ -g s) t) =
      -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a))) := by
  cases isEmpty_or_nonempty ι
  · simp [entropicObjective_def, dotProduct]
  exact (entropicObjective_eq_neg_log_sum_exp_iff_exists η g t (hedge_play_mem_simplex η _ t)).2
    ⟨(∑ b, exp (-(η * ∑ s ∈ range t, g s b)))⁻¹, fun a ↦ by
      rw [hedge_play_neg_apply, div_eq_inv_mul]⟩

/-- On the simplex, the objective takes the value `-log ∑ a, exp (-(η * ∑_{s < t} g s a))` only
at the strategy that Hedge plays at round `t` against the payoffs `-g`. -/
theorem entropicObjective_eq_neg_log_sum_exp_iff (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ)
    {q : ι → ℝ} (hq : q ∈ simplex ι) :
    entropicObjective η g t q = -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a))) ↔
      q = (hedge η).play (fun s ↦ -g s) t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ entropicObjective_hedge_play_neg η g t⟩
  obtain ⟨c, hc⟩ := (entropicObjective_eq_neg_log_sum_exp_iff_exists η g t hq).1 h
  -- Summing `q a = c * exp (-(η * ∑_{s < t} g s a))` over `a` gives `c = 1 / Z`.
  have hc' : c * ∑ a, exp (-(η * ∑ s ∈ range t, g s a)) = 1 := by
    rw [mul_sum, ← (mem_simplex_iff.1 hq).2]
    exact sum_congr rfl fun a _ ↦ (hc a).symm
  funext a
  rw [hedge_play_neg_apply, hc a, eq_div_iff (right_ne_zero_of_mul_eq_one hc')]
  linear_combination exp (-(η * ∑ s ∈ range t, g s a)) * hc'

/-- **Hedge is follow the regularized leader with the entropic regularizer.** The strategy that
Hedge with rate `η` plays at round `t` against the payoffs `-g` minimizes
`∑ a, q a * log (q a) + η * ∑_{s < t} g s ⬝ᵥ q` over the simplex. -/
theorem hedge_play_neg_isMinOn_entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    IsMinOn (entropicObjective η g t) (simplex ι) ((hedge η).play (fun s ↦ -g s) t) :=
  isMinOn_iff.2 fun _ hq ↦ (entropicObjective_hedge_play_neg η g t).trans_le
    (neg_log_sum_exp_le_entropicObjective η g t hq)

/-- The strategy that Hedge plays at round `t` against the payoffs `-g` is the only minimizer
over the simplex of the objective of follow the regularized leader with the negative entropy. -/
theorem isMinOn_entropicObjective_iff (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ}
    (hq : q ∈ simplex ι) :
    IsMinOn (entropicObjective η g t) (simplex ι) q ↔ q = (hedge η).play (fun s ↦ -g s) t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hedge_play_neg_isMinOn_entropicObjective η g t⟩
  have : Nonempty ι := by
    by_contra hι
    simp [not_nonempty_iff.1 hι] at hq
  refine (entropicObjective_eq_neg_log_sum_exp_iff η g t hq).1 (le_antisymm ?_
    (neg_log_sum_exp_le_entropicObjective η g t hq))
  rw [← entropicObjective_hedge_play_neg η g t]
  exact isMinOn_iff.1 h _ (hedge_play_mem_simplex η _ t)

end TauCeti.OnlineConvexOptimization
