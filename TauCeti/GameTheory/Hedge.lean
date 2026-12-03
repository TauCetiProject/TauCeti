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
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# Hedge

`TauCeti.hedge` is the exponential-weights `TauCeti.OnlineAlgorithm` for maximizing payoffs.
`TauCeti.hedge_play` and `TauCeti.hedge_play_apply` express its plays in terms of the cumulative
payoffs, and `TauCeti.hedge_play_mem_simplex` shows they are mixed strategies when there is an
action to play. `TauCeti.hedge_regret_le` uses finite Hoeffding to bound the external regret
against each fixed action.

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

/-- At a positive learning rate `η`, Hedge on payoffs of range `Δ` has regret against every
fixed action bounded by `Real.log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8` after `T` rounds.
See Cesa-Bianchi and Lugosi, *Prediction, Learning, and Games*, Theorem 2.2. -/
theorem hedge_regret_le {η Δ : ℝ} (hη : 0 < η) {u : ℕ → ι → ℝ} (hu : HasRange u Δ)
    (T : ℕ) (a : ι) :
    regret ((hedge η).play u) u T a ≤ Real.log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8 := by
  classical
  let : Nonempty ι := ⟨a⟩
  let W (t : ℕ) := ∑ b : ι, Real.exp (η * ∑ s ∈ range t, u s b)
  have hW (t : ℕ) : 0 < W t := sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  have hW0 : W 0 = (Fintype.card ι : ℝ) := by simp [W]
  let c (t : ℕ) := ⨅ b, u t b
  have hc (t : ℕ) (i : ι) : u t i ∈ Set.Icc (c t) (c t + Δ) := by
    have hlower : c t ≤ u t i := ciInf_le (Set.finite_range (u t)).bddBelow i
    have hupper : u t i - Δ ≤ c t := le_ciInf fun b ↦ sub_le_comm.mp (hu.sub_le t i b)
    exact ⟨hlower, sub_le_iff_le_add.mp hupper⟩
  have hstep (t : ℕ) : Real.log (W (t + 1)) - Real.log (W t) ≤
      η * ((hedge η).play u t ⬝ᵥ u t) + η ^ 2 * Δ ^ 2 / 8 := by
    have hp := hedge_play_mem_simplex η u t
    rw [simplex_def] at hp
    obtain ⟨p, hp⟩ := hp
    have hHoeffding := p.sum_weights_mul_exp_le (fun i _ ↦ hc t i) η
    have hpWeights : ⇑p.weights = (hedge η).play u t := hp
    rw [hpWeights, add_sub_cancel_left] at hHoeffding
    have hRatio : W (t + 1) / W t =
        ∑ i, (hedge η).play u t i * Real.exp (η * u t i) := by
      simp only [W, sum_div, sum_range_succ, mul_add, Real.exp_add, hedge_play_apply,
        div_mul_eq_mul_div]
    rw [← Real.log_div (hW (t + 1)).ne' (hW t).ne',
      Real.log_le_iff_le_exp (div_pos (hW (t + 1)) (hW t)), hRatio]
    exact hHoeffding
  have hpot (t : ℕ) :
      Real.log (W t) + η * regret ((hedge η).play u) u t a ≤
        Real.log (W 0) + η * (∑ s ∈ range t, u s a) + η ^ 2 * Δ ^ 2 * t / 8 := by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [regret_succ, sum_range_succ, Nat.cast_succ]
        linarith only [ih, hstep t]
  have hAction : η * (∑ s ∈ range T, u s a) ≤ Real.log (W T) := by
    rw [Real.le_log_iff_exp_le (hW T)]
    exact single_le_sum (fun b _ ↦ (Real.exp_pos (η * ∑ s ∈ range T, u s b)).le) (mem_univ a)
  have hDiv : η * (Real.log (Fintype.card ι) / η) = Real.log (Fintype.card ι) := by
    rw [mul_div_cancel₀ _ hη.ne']
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add, hDiv]
  have hT := hpot T
  rw [hW0] at hT
  linarith only [hT, hAction]

end TauCeti
