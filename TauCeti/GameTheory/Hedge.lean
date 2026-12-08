/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# Hedge

`TauCeti.hedge` is the exponential-weights `TauCeti.OnlineAlgorithm` for maximizing payoffs.
`TauCeti.hedge_play`, `TauCeti.hedge_play_apply` and
`TauCeti.hedge_play_eq_normalizeWeights` express its plays in terms of the cumulative payoffs,
and `TauCeti.hedge_play_mem_simplex` shows they are mixed strategies when there is an action to
play. The total weight `TauCeti.hedgePotential` satisfies the one-round bound
`TauCeti.log_hedgePotential_succ_sub_log_le` and the cumulative bound
`TauCeti.log_hedgePotential_le`.
`TauCeti.regret_hedge_le` bounds the regret against each fixed action by
`Real.log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8` at positive learning rate `η` for payoffs of
range `Δ` over `T` rounds, using `Convexity.StdSimplex.sum_weights_mul_exp_le`.
`TauCeti.regret_hedge_le_sqrt` tunes the learning rate to `√(8 * Real.log n / T) / Δ`, for `n`
actions, giving the regret bound `Δ * √(T * Real.log n / 2)`.

## References

* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences **55** (1997), 119–139,
  Section 2.
* N. Cesa-Bianchi and G. Lugosi, *Prediction, learning, and games*, Cambridge University Press,
  2006, Theorem 2.2.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Hedge with learning rate `η` weights each action by the exponential of `η` times its
cumulative payoff in `history`, then divides by the total weight. -/
noncomputable def hedge (η : ℝ) : OnlineAlgorithm ι := fun t history ↦
  normalizeWeights (fun a ↦ Real.exp (η * ∑ s : Fin t, history s a))

/-- Hedge assigns each action its normalized exponential weight for any payoff history. -/
@[simp]
theorem hedge_apply (η : ℝ) (t : ℕ) (history : Fin t → ι → ℝ) (a : ι) :
    hedge η t history a =
      Real.exp (η * ∑ s : Fin t, history s a) /
        ∑ b : ι, Real.exp (η * ∑ s : Fin t, history s b) := by
  rw [hedge, normalizeWeights_apply]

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

/-- At time `t`, Hedge with rate `η` plays the normalization of the exponential weights
`Real.exp (η * ∑ s ∈ range t, u s a)`. -/
theorem hedge_play_eq_normalizeWeights (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    (hedge η).play u t = normalizeWeights fun a ↦ Real.exp (η * ∑ s ∈ range t, u s a) := by
  rw [hedge_play]
  funext a
  rw [normalizeWeights_apply]

/-- For a nonempty action type, Hedge's play at time `t` is a point of the probability simplex. -/
theorem hedge_play_mem_simplex [Nonempty ι] (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    (hedge η).play u t ∈ simplex ι := by
  rw [hedge_play_eq_normalizeWeights]
  exact normalizeWeights_mem_simplex_of_pos fun _ ↦ Real.exp_pos _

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
  have hsum := sum_le_sum (s := range T) fun t _ ↦ by
    obtain ⟨c, hc⟩ := hu.exists_mem_Icc t
    exact log_hedgePotential_succ_sub_log_le η t hc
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


/-- **The regret bound of Hedge with a tuned learning rate**: for payoffs of range `Δ` over `n`
actions, Hedge with the learning rate `η = √(8 * Real.log n / T) / Δ` has regret at most
`Δ * √(T * Real.log n / 2)` against every action after `T` rounds.
See Cesa-Bianchi and Lugosi, *Prediction, Learning, and Games*, Theorem 2.2.

The learning rate is positive when `n ≥ 2`, `T ≥ 1` and `Δ > 0`. In each degenerate case
(`n = 1`, `T = 0` or `Δ = 0`) the bound is `0`, and so is the regret. -/
theorem regret_hedge_le_sqrt {Δ : ℝ} {u : ℕ → ι → ℝ} (hu : HasRange u Δ) (T : ℕ) (a : ι) :
    regret ((hedge (√(8 * Real.log (Fintype.card ι) / T) / Δ)).play u) u T a ≤
      Δ * √(T * Real.log (Fintype.card ι) / 2) := by
  have : Nonempty ι := ⟨a⟩
  -- Hedge plays mixed strategies, of total weight `1`, against every payoff sequence.
  have hp (η : ℝ) (v : ℕ → ι → ℝ) (t : ℕ) (_ : t < T) : ∑ i, (hedge η).play v t i = 1 :=
    (mem_simplex_iff.1 (hedge_play_mem_simplex η v t)).2
  -- A single action: every regret is `0`.
  by_cases hn : Fintype.card ι ≤ 1
  · have := Fintype.card_le_one_iff_subsingleton.1 hn
    rw [regret_eq_zero_of_subsingleton (hp _ u)]
    have := hu.nonneg
    positivity
  -- No rounds: the regret is `0`.
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  -- Range `0`: the payoffs at each time are equal across actions, and every regret is `0`.
  rcases hu.nonneg.eq_or_lt with rfl | hΔ
  · have hconst : u = fun t _ ↦ u t a := funext₂ fun t b ↦
      le_antisymm (by linarith [hu.sub_le t b a]) (by linarith [hu.sub_le t a b])
    rw [hconst, regret_const (hp _ _)]
    simp
  have hT : (0 : ℝ) < T := by exact_mod_cast hT
  have hL : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast not_le.1 hn)
  obtain ⟨r, hr⟩ : ∃ r, r = √(8 * Real.log (Fintype.card ι) / T) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) hL) hT)
  -- Express `Real.log n` through `r`, so that both terms of the bound equal `Δ * r * T / 8`.
  have hLr : Real.log (Fintype.card ι) = r ^ 2 * T / 8 := by
    rw [hr, Real.sq_sqrt (by positivity)]
    field_simp
  rw [← hr]
  refine (regret_hedge_le (div_pos hr0 hΔ) hu T a).trans_eq ?_
  rw [hLr, show (T : ℝ) * (r ^ 2 * T / 8) / 2 = (r * T / 4) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

end TauCeti
