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
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Analysis.SpecialFunctions.Log.SumExp.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# Hedge

`TauCeti.hedge` is the exponential-weights `TauCeti.OnlineAlgorithm` for maximizing payoffs.
`TauCeti.hedge_play_eq_normalizeWeights` and `TauCeti.hedge_play_apply` express its plays in
terms of the cumulative payoffs,
and `TauCeti.hedge_play_mem_simplex` shows they are mixed strategies when there is an action to
play. The total weight `TauCeti.hedgePotential` satisfies the one-round bound
`TauCeti.log_hedgePotential_succ_sub_log_le` and the cumulative bound
`TauCeti.log_hedgePotential_le`.
`TauCeti.regret_hedge_le` bounds the regret against each fixed action by
`Real.log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8` at positive learning rate `η` for payoffs of
range `Δ` over `T` rounds, using `Convexity.StdSimplex.sum_weights_mul_exp_le`.
`TauCeti.regret_hedge_le_sqrt` tunes the learning rate to `√(8 * Real.log n / T) / Δ`, for `n`
actions, giving the regret bound `Δ * √(T * Real.log n / 2)`.

When the payoffs are only bounded above, by `c t` at round `t`, the Hoeffding step is replaced by
the quadratic bound `Real.exp_le_one_add_add_sq_div_two_of_nonpos` on the exponential of the
nonpositive `-η * (c t - u t i)`. This gives the second-order bounds
`TauCeti.log_hedgePotential_succ_sub_log_le_of_le`, `TauCeti.log_hedgePotential_le_of_le` and
`TauCeti.regret_hedge_le_of_le`: at a positive learning rate `η`, the regret against each action
is at most `Real.log (Fintype.card ι) / η + η / 2 * ∑_{t < T} ∑_i p t i * (c t - u t i) ^ 2`,
where `p t` is Hedge's play at round `t`. The correction is the expected squared shortfall under
Hedge's own plays, with no bound on how negative the payoffs may be. This is the potential argument
behind the regret bound of Exp3, which runs Hedge on importance-weighted estimates of the rewards:
those estimates are at most `1` but may be very negative.

## References

* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences **55** (1997), 119–139,
  Section 2.
* N. Cesa-Bianchi and G. Lugosi, *Prediction, learning, and games*, Cambridge University Press,
  2006, Theorem 2.2.
* T. Lattimore and Cs. Szepesvári, *Bandit algorithms*, Cambridge University Press, 2020,
  proof of Theorem 11.2, inequalities (11.14) and (11.15), for the second-order bound.
* S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and nonstochastic multi-armed
  bandit problems*, Found. Trends Mach. Learn. **5** (2012), 1–122, proof of Theorem 3.1.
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

/-- At time `t`, Hedge with rate `η` plays the normalization of the exponential weights
`Real.exp (η * ∑ s ∈ range t, u s a)`, computed from precisely the payoffs `u s` with `s < t`. -/
theorem hedge_play_eq_normalizeWeights (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    (hedge η).play u t = normalizeWeights fun a ↦ Real.exp (η * ∑ s ∈ range t, u s a) := by
  have hsum (b : ι) : (∑ s : Fin t, u s b) = ∑ s ∈ range t, u s b :=
    Fin.sum_univ_eq_sum_range (fun s ↦ u s b) t
  rw [OnlineAlgorithm.play_def, hedge]
  simp only [hsum]

/-- The probability with which Hedge plays `a` at time `t` is its exponential weight divided by
the sum of the weights of all actions. -/
@[simp]
theorem hedge_play_apply (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    (hedge η).play u t a =
      Real.exp (η * ∑ s ∈ range t, u s a) /
        ∑ b : ι, Real.exp (η * ∑ s ∈ range t, u s b) := by
  rw [hedge_play_eq_normalizeWeights, normalizeWeights_apply]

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

/-- Hedge's total weight is positive when there is an action. -/
theorem hedgePotential_pos [Nonempty ι] (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    0 < hedgePotential η u t := by
  rw [hedgePotential_apply]
  exact univ.sum_exp_pos univ_nonempty _

/-- From round `t` to round `t + 1`, Hedge's total weight is multiplied by the expectation of
`Real.exp (η * u t i)` under Hedge's play at round `t`. -/
theorem hedgePotential_succ_div (η : ℝ) (u : ℕ → ι → ℝ) (t : ℕ) :
    hedgePotential η u (t + 1) / hedgePotential η u t =
      ∑ i, (hedge η).play u t i * Real.exp (η * u t i) := by
  simp only [hedgePotential_apply, sum_div, sum_range_succ, mul_add, Real.exp_add,
    hedge_play_apply, div_mul_eq_mul_div]

/-- The log of Hedge's total weight after `T` rounds is at least `η` times the cumulative payoff
of any single action. -/
theorem mul_sum_le_log_hedgePotential (η : ℝ) (u : ℕ → ι → ℝ) (T : ℕ) (a : ι) :
    η * ∑ s ∈ range T, u s a ≤ Real.log (hedgePotential η u T) := by
  have hWeight : Real.exp (η * ∑ s ∈ range T, u s a) ≤ hedgePotential η u T := by
    rw [hedgePotential_apply]
    exact single_le_sum (fun b _ ↦ (Real.exp_pos (η * ∑ s ∈ range T, u s b)).le) (mem_univ a)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hWeight)).2 hWeight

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
  have hp := hedge_play_mem_simplex η u t
  rw [simplex_def] at hp
  obtain ⟨p, hp⟩ := hp
  have hHoeffding := p.sum_weights_mul_exp_le (fun i _ ↦ hc i) η
  have hpWeights : ⇑p.weights = (hedge η).play u t := hp
  rw [hpWeights, add_sub_cancel_left] at hHoeffding
  have hW (s : ℕ) := hedgePotential_pos η u s
  rw [← Real.log_div (hW (t + 1)).ne' (hW t).ne',
    Real.log_le_iff_le_exp (div_pos (hW (t + 1)) (hW t)), hedgePotential_succ_div]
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
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add, mul_div_cancel₀ _ hη.ne', regret_def, sum_sub_distrib]
  linarith only [log_hedgePotential_le η hu T, mul_sum_le_log_hedgePotential η u T a]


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

/-! ### Payoffs bounded above -/

/-- If this round's payoffs are at most `c`, then for `0 ≤ η` the increase in Hedge's log
potential is at most `η` times its expected payoff plus `η ^ 2 / 2` times the expected square of
the shortfall `c - u t i` under Hedge's play. No lower bound on the payoffs is needed. -/
theorem log_hedgePotential_succ_sub_log_le_of_le {η : ℝ} (hη : 0 ≤ η) {u : ℕ → ι → ℝ} (t : ℕ)
    {c : ℝ} (hc : ∀ i, u t i ≤ c) :
    Real.log (hedgePotential η u (t + 1)) - Real.log (hedgePotential η u t) ≤
      η * ((hedge η).play u t ⬝ᵥ u t) +
        η ^ 2 / 2 * ∑ i, (hedge η).play u t i * (c - u t i) ^ 2 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [hedgePotential_apply, dotProduct]
  set p := (hedge η).play u t
  have hW (s : ℕ) := hedgePotential_pos η u s
  obtain ⟨hp0, hp1⟩ : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
    mem_simplex_iff.1 (hedge_play_mem_simplex η u t)
  -- Termwise, `exp (η * u) = exp (η * c) * exp (-(η * (c - u)))`, and the second factor is at
  -- most its second-order Taylor polynomial since its argument is nonpositive.
  have hterm (i : ι) : p i * Real.exp (η * u t i) ≤ Real.exp (η * c) *
      (p i - η * (p i * (c - u t i)) + η ^ 2 / 2 * (p i * (c - u t i) ^ 2)) := by
    have hle := Real.exp_le_one_add_add_sq_div_two_of_nonpos
      (neg_nonpos.2 (mul_nonneg hη (sub_nonneg.2 (hc i))))
    have hsplit : Real.exp (η * u t i) = Real.exp (η * c) * Real.exp (-(η * (c - u t i))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    calc p i * (Real.exp (η * c) * Real.exp (-(η * (c - u t i))))
        ≤ p i * (Real.exp (η * c) * (1 + -(η * (c - u t i)) + (-(η * (c - u t i))) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le) (hp0 i)
      _ = _ := by ring
  have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦ hterm i
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp1] at hsum
  set L := ∑ i, p i * (c - u t i)
  set Q := ∑ i, p i * (c - u t i) ^ 2
  -- The expected shortfall is `c` minus the expected payoff, since `p` sums to `1`.
  have hL : L = c - p ⬝ᵥ u t := sum_mul_sub_eq_sub_dotProduct hp1 (u t) c
  have hexp : 1 - η * L + η ^ 2 / 2 * Q ≤ Real.exp (-(η * L) + η ^ 2 / 2 * Q) := by
    linarith [Real.add_one_le_exp (-(η * L) + η ^ 2 / 2 * Q)]
  rw [← Real.log_div (hW (t + 1)).ne' (hW t).ne',
    Real.log_le_iff_le_exp (div_pos (hW (t + 1)) (hW t)), hedgePotential_succ_div]
  calc ∑ i, p i * Real.exp (η * u t i)
      ≤ Real.exp (η * c) * (1 - η * L + η ^ 2 / 2 * Q) := hsum
    _ ≤ Real.exp (η * c) * Real.exp (-(η * L) + η ^ 2 / 2 * Q) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = Real.exp (η * (p ⬝ᵥ u t) + η ^ 2 / 2 * Q) := by
        rw [← Real.exp_add, hL]
        congr 1
        ring

/-- If the payoffs of each round `t < T` are at most `c t`, then for `0 ≤ η` Hedge's log
potential after `T` rounds is at most its initial log potential plus `η` times its cumulative
expected payoff and `η ^ 2 / 2` times the cumulative expected squared shortfall
`∑_{t < T} ∑_i p t i * (c t - u t i) ^ 2`, where `p t` is Hedge's play at round `t`. -/
theorem log_hedgePotential_le_of_le {η : ℝ} (hη : 0 ≤ η) {u : ℕ → ι → ℝ} {c : ℕ → ℝ} {T : ℕ}
    (hc : ∀ t < T, ∀ i, u t i ≤ c t) :
    Real.log (hedgePotential η u T) ≤ Real.log (Fintype.card ι) +
      η * (∑ t ∈ range T, (hedge η).play u t ⬝ᵥ u t) +
        η ^ 2 / 2 * ∑ t ∈ range T, ∑ i, (hedge η).play u t i * (c t - u t i) ^ 2 := by
  have hsum := sum_le_sum (s := range T) fun t ht ↦
    log_hedgePotential_succ_sub_log_le_of_le hη t (hc t (mem_range.1 ht))
  rw [sum_range_sub (fun t ↦ Real.log (hedgePotential η u t)), sum_add_distrib, ← mul_sum,
    ← mul_sum] at hsum
  have hW0 : hedgePotential η u 0 = (Fintype.card ι : ℝ) := by simp
  rw [hW0] at hsum
  linarith only [hsum]

/-- **The second-order regret bound of Hedge.** If the payoffs of each round `t < T` are at
most `c t`, then at a positive learning rate `η` Hedge's regret against every action after `T`
rounds is at most
`Real.log (Fintype.card ι) / η + η / 2 * ∑_{t < T} ∑_i p t i * (c t - u t i) ^ 2`,
where `p t` is Hedge's play at round `t`. The payoffs need not be bounded below.
See Lattimore and Szepesvári, *Bandit algorithms*, proof of Theorem 11.2. -/
theorem regret_hedge_le_of_le {η : ℝ} (hη : 0 < η) {u : ℕ → ι → ℝ} {c : ℕ → ℝ} {T : ℕ}
    (hc : ∀ t < T, ∀ i, u t i ≤ c t) (a : ι) :
    regret ((hedge η).play u) u T a ≤ Real.log (Fintype.card ι) / η +
      η / 2 * ∑ t ∈ range T, ∑ i, (hedge η).play u t i * (c t - u t i) ^ 2 := by
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add, mul_div_cancel₀ _ hη.ne', regret_def, sum_sub_distrib]
  have h := log_hedgePotential_le_of_le hη.le hc
  linarith only [h, mul_sum_le_log_hedgePotential η u T a]

end TauCeti
