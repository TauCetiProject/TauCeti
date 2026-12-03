/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# Hedge

`TauCeti.hedge` is the exponential-weights `TauCeti.OnlineAlgorithm` for maximizing payoffs.
`TauCeti.hedge_play` and `TauCeti.hedge_play_apply` express its plays in terms of the cumulative
payoffs, and `TauCeti.hedge_play_mem_simplex` shows they are mixed strategies when there is an
action to play. The total weight `TauCeti.hedgePotential` satisfies the one-round bound
`TauCeti.log_hedgePotential_succ_sub_log_le` and the cumulative bound
`TauCeti.log_hedgePotential_le`.
`TauCeti.regret_hedge_le` bounds the regret against each fixed action by
`Real.log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8` at positive learning rate `η` for payoffs of
range `Δ` over `T` rounds, using `Convexity.StdSimplex.sum_weights_mul_exp_le`.

## References

* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences **55** (1997), 119–139,
  Section 2.
-/

public section

open Finset Matrix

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

/-- The total weight of Hedge at time `t`, summing over actions the exponential of `η`
times each action's cumulative payoff. -/
noncomputable def hedgePotential (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  ∑ b : ι, Real.exp (η * ∑ s ∈ range t, u s b)

/-- Hedge’s total weight is the sum of the exponentiated cumulative payoffs. -/
@[simp] theorem hedgePotential_apply (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    hedgePotential η u t = ∑ b : ι, Real.exp (η * ∑ s ∈ range t, u s b) :=
  (rfl)

/-- If this round's payoffs lie in `[c, c + Δ]`, the increase in Hedge's log potential
is at most `η` times its expected payoff plus `η ^ 2 * Δ ^ 2 / 8`. -/
theorem log_hedgePotential_succ_sub_log_le (η : ℝ) {u : ℕ → ι → ℝ} (t : ℕ) {c Δ : ℝ}
    (hc : ∀ i, u t i ∈ Set.Icc c (c + Δ)) :
    Real.log (hedgePotential η u (t + 1)) - Real.log (hedgePotential η u t) ≤
      η * ((hedge η).play u t ⬝ᵥ u t) + η ^ 2 * Δ ^ 2 / 8 := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [hedgePotential_apply, dotProduct, univ_eq_empty, sum_empty, sub_self, mul_zero,
      zero_add]
    positivity
  have hW (s : ℕ) : 0 < hedgePotential η u s := by
    rw [hedgePotential_apply]
    exact sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  have hp := hedge_play_mem_simplex η u t
  rw [simplex_def] at hp
  obtain ⟨p, hp⟩ := hp
  have hHoeffding := p.sum_weights_mul_exp_le (fun i _ ↦ hc i) η
  have hpWeights : ⇑p.weights = (hedge η).play u t := hp
  rw [hpWeights, add_sub_cancel_left] at hHoeffding
  have hRatio : hedgePotential η u (t + 1) / hedgePotential η u t =
      ∑ i, (hedge η).play u t i * Real.exp (η * u t i) := by
    simp only [hedgePotential_apply, sum_div, sum_range_succ, mul_add, Real.exp_add,
      hedge_play_apply, div_mul_eq_mul_div]
  rw [← Real.log_div (hW (t + 1)).ne' (hW t).ne',
    Real.log_le_iff_le_exp (div_pos (hW (t + 1)) (hW t)), hRatio]
  exact hHoeffding

/-- For payoffs of range `Δ`, Hedge's log potential after `T` rounds is bounded by its
initial log potential plus `η` times its cumulative expected payoff and the correction
`η ^ 2 * Δ ^ 2 * T / 8`. -/
theorem log_hedgePotential_le (η : ℝ) {u : ℕ → ι → ℝ} {Δ : ℝ} (hu : HasRange u Δ) (T : ℕ) :
    Real.log (hedgePotential η u T) ≤ Real.log (Fintype.card ι) +
      η * (∑ t ∈ range T, (hedge η).play u t ⬝ᵥ u t) + η ^ 2 * Δ ^ 2 * T / 8 := by
  have hc (t : ℕ) (i : ι) : u t i ∈ Set.Icc (⨅ j, u t j) ((⨅ j, u t j) + Δ) := by
    have : Nonempty ι := ⟨i⟩
    refine Set.mem_Icc.2 ⟨Finite.ciInf_le (u t) i, ?_⟩
    have hlower : u t i - Δ ≤ ⨅ j, u t j := le_ciInf fun j ↦
      sub_le_comm.mp (hu.sub_le t i j)
    exact sub_le_iff_le_add.mp hlower
  have hsum := sum_le_sum (s := range T) fun t _ ↦
    log_hedgePotential_succ_sub_log_le η t (hc t)
  rw [sum_range_sub (fun t ↦ Real.log (hedgePotential η u t))] at hsum
  -- Sum the expected payoffs and count the identical per-round corrections.
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  have hW0 : hedgePotential η u 0 = (Fintype.card ι : ℝ) := by simp
  rw [hW0] at hsum
  linarith only [hsum]

/-- At a positive learning rate `η`, Hedge on payoffs of range `Δ` has regret against every
fixed action bounded by `Real.log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8` after `T` rounds.
See Cesa-Bianchi and Lugosi, *Prediction, Learning, and Games*, Theorem 2.2. -/
theorem regret_hedge_le {η Δ : ℝ} (hη : 0 < η) {u : ℕ → ι → ℝ} (hu : HasRange u Δ)
    (T : ℕ) (a : ι) :
    regret ((hedge η).play u) u T a ≤ Real.log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8 := by
  classical
  have hAction : η * (∑ s ∈ range T, u s a) ≤ Real.log (hedgePotential η u T) := by
    have hWeight : Real.exp (η * ∑ s ∈ range T, u s a) ≤ hedgePotential η u T := by
      rw [hedgePotential_apply]
      exact single_le_sum (fun b _ ↦ (Real.exp_pos (η * ∑ s ∈ range T, u s b)).le) (mem_univ a)
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hWeight)).2 hWeight
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add, mul_div_cancel₀ _ hη.ne', regret_def, sum_sub_distrib]
  linarith only [log_hedgePotential_le η hu T, hAction]

end TauCeti
