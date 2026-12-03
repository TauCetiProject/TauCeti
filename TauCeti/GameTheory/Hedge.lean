/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.Convex.StdSimplex.Hoeffding

/-!
# Hedge

`TauCeti.hedge` is the exponential-weights `TauCeti.OnlineAlgorithm` for maximizing payoffs.
`TauCeti.hedge_play` and `TauCeti.hedge_play_apply` express its plays in terms of the cumulative
payoffs, and `TauCeti.hedge_play_mem_simplex` shows they are mixed strategies when there is an
action to play.

## Main results

* `TauCeti.hedge_regret_le`: for a learning rate `η > 0` and payoffs of range `Δ` over `n`
  actions, the regret of Hedge against every action after `T` rounds is at most
  `log n / η + η Δ² T / 8`.
* `TauCeti.hedge_regret_le_sqrt`: the learning rate `η = √(8 log n / T) / Δ` gives the regret
  bound `Δ √(T log n / 2)`.

The proof follows the total exponential weight `∑ b, exp (η * ∑ s ∈ range t, u s b)`: it is `n`
at `t = 0`, at least the weight of each single action, and Hoeffding's lemma for the mixed
strategy played at time `t` (`TauCeti.sum_mul_exp_mul_le_of_mem_simplex`) bounds its growth in
one round by the factor `exp (η * (p t ⬝ᵥ u t) + η² Δ² / 8)`.

## References

* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences **55** (1997), 119–139,
  Section 2 and Theorem 2.
* N. Cesa-Bianchi and G. Lugosi, *Prediction, learning, and games*, Cambridge University Press,
  2006, Theorem 2.2.
-/

public section

open Finset Matrix Real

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

/-! ### The regret bound -/

/-- For payoffs of range `Δ`, one round of Hedge multiplies the total exponential weight by at
most `exp (η * (p t ⬝ᵥ u t) + η ^ 2 * Δ ^ 2 / 8)`, where `p t` is the strategy Hedge plays at
time `t`. -/
private theorem sum_exp_succ_le [Nonempty ι] (η : ℝ) {u : ℕ → ι → ℝ} {Δ : ℝ}
    (hu : HasRange u Δ) (t : ℕ) :
    ∑ b, exp (η * ∑ s ∈ range (t + 1), u s b) ≤
      (∑ b, exp (η * ∑ s ∈ range t, u s b)) *
        exp (η * ((hedge η).play u t ⬝ᵥ u t) + η ^ 2 * Δ ^ 2 / 8) := by
  have hW : 0 < ∑ b, exp (η * ∑ s ∈ range t, u s b) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hsplit : ∑ b, exp (η * ∑ s ∈ range (t + 1), u s b) =
      (∑ b, exp (η * ∑ s ∈ range t, u s b)) *
        ∑ b, (hedge η).play u t b * exp (η * u t b) := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hedge_play_apply, sum_range_succ, mul_add, exp_add]
    field_simp
  -- The payoffs at time `t` lie in `[u t b₀, u t b₀ + Δ]` for a worst action `b₀`.
  obtain ⟨b₀, hb₀⟩ := Finite.exists_min (u t)
  have hc (a : ι) : u t a ∈ Set.Icc (u t b₀) (u t b₀ + Δ) :=
    ⟨hb₀ a, by linarith [hu.sub_le t a b₀]⟩
  rw [hsplit]
  gcongr
  simpa using sum_mul_exp_mul_le_of_mem_simplex (hedge_play_mem_simplex η u t) hc η

/-- After `T` rounds of payoffs of range `Δ`, the total exponential weight of Hedge is at most
`n * exp (η * ∑ t ∈ range T, p t ⬝ᵥ u t + η ^ 2 * Δ ^ 2 * T / 8)`, where `p t` are its plays. -/
private theorem sum_exp_le [Nonempty ι] (η : ℝ) {u : ℕ → ι → ℝ} {Δ : ℝ} (hu : HasRange u Δ)
    (T : ℕ) :
    ∑ b, exp (η * ∑ s ∈ range T, u s b) ≤
      Fintype.card ι *
        exp (η * ∑ t ∈ range T, (hedge η).play u t ⬝ᵥ u t + η ^ 2 * Δ ^ 2 * T / 8) := by
  induction T with
  | zero => simp
  | succ T ih =>
    calc ∑ b, exp (η * ∑ s ∈ range (T + 1), u s b)
        ≤ (∑ b, exp (η * ∑ s ∈ range T, u s b)) *
            exp (η * ((hedge η).play u T ⬝ᵥ u T) + η ^ 2 * Δ ^ 2 / 8) :=
          sum_exp_succ_le η hu T
      _ ≤ Fintype.card ι *
            exp (η * ∑ t ∈ range T, (hedge η).play u t ⬝ᵥ u t + η ^ 2 * Δ ^ 2 * T / 8) *
            exp (η * ((hedge η).play u T ⬝ᵥ u T) + η ^ 2 * Δ ^ 2 / 8) := by
          gcongr
      _ = Fintype.card ι * exp (η * ∑ t ∈ range (T + 1), (hedge η).play u t ⬝ᵥ u t +
            η ^ 2 * Δ ^ 2 * ↑(T + 1) / 8) := by
          rw [mul_assoc, ← exp_add, sum_range_succ]
          push_cast
          ring_nf

/-- **The regret bound of Hedge**: for a learning rate `η > 0` and payoffs of range `Δ` over
`n` actions, the regret of Hedge against every action after `T` rounds is at most
`log n / η + η Δ² T / 8`. -/
theorem hedge_regret_le {η Δ : ℝ} (hη : 0 < η) (u : ℕ → ι → ℝ) (hu : HasRange u Δ) (T : ℕ)
    (a : ι) :
    regret ((hedge η).play u) u T a ≤ log (Fintype.card ι) / η + η * Δ ^ 2 * T / 8 := by
  have : Nonempty ι := ⟨a⟩
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- The weight of the single action `a` is at most the total weight.
  have hle := (single_le_sum (f := fun b ↦ exp (η * ∑ s ∈ range T, u s b))
    (fun b _ ↦ (exp_pos _).le) (mem_univ a)).trans (sum_exp_le η hu T)
  have hlog := log_le_log (exp_pos _) hle
  rw [log_exp, log_mul hn.ne' (exp_pos _).ne', log_exp] at hlog
  rw [regret_def, sum_sub_distrib, div_add' _ _ _ hη.ne', le_div_iff₀ hη]
  nlinarith

/-- **The regret bound of Hedge with a tuned learning rate**: for payoffs of range `Δ` over `n`
actions, Hedge with the learning rate `η = √(8 log n / T) / Δ` has regret at most
`Δ √(T log n / 2)` against every action after `T` rounds.

The learning rate is positive when `n ≥ 2`, `T ≥ 1` and `Δ > 0`. In each degenerate case
(`n = 1`, `T = 0` or `Δ = 0`) the bound is `0`, and so is the regret. -/
theorem hedge_regret_le_sqrt {Δ : ℝ} (u : ℕ → ι → ℝ) (hu : HasRange u Δ) (T : ℕ) (a : ι) :
    regret ((hedge (√(8 * log (Fintype.card ι) / T) / Δ)).play u) u T a ≤
      Δ * √(T * log (Fintype.card ι) / 2) := by
  have : Nonempty ι := ⟨a⟩
  set η := √(8 * log (Fintype.card ι) / T) / Δ
  -- Hedge plays mixed strategies, of total weight `1`, against every payoff sequence.
  have hp (v : ℕ → ι → ℝ) (t : ℕ) (_ : t < T) : ∑ i, (hedge η).play v t i = 1 :=
    (mem_simplex_iff.1 (hedge_play_mem_simplex η v t)).2
  have hΔ0 := hu.nonneg
  -- A single action: every regret is `0`.
  by_cases hn : Fintype.card ι ≤ 1
  · have := Fintype.card_le_one_iff_subsingleton.1 hn
    rw [regret_eq_zero_of_subsingleton (hp u)]
    positivity
  -- No rounds: the regret is `0`.
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  -- Range `0`: the payoffs at each time are equal across actions, and every regret is `0`.
  rcases hΔ0.eq_or_lt with rfl | hΔ
  · have hconst : u = fun t _ ↦ u t a := funext₂ fun t b ↦
      le_antisymm (by linarith [hu.sub_le t b a]) (by linarith [hu.sub_le t a b])
    rw [hconst, regret_const (hp _)]
    simp
  set L := log (Fintype.card ι)
  set r := √(8 * L / T)
  have hL : 0 < L := log_pos (by exact_mod_cast (not_le.1 hn))
  have : (0 : ℝ) < T := by exact_mod_cast hT
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 8 * L / T := sq_sqrt (by positivity)
  -- With `r ^ 2 = 8 L / T`, both terms of the bound equal `Δ r T / 8`.
  have hsqrt : √(T * L / 2) = r * T / 4 := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, mul_pow, hr2]
    field_simp
    ring
  refine (hedge_regret_le (div_pos hr hΔ) u hu T a).trans_eq ?_
  rw [hsqrt]
  field_simp
  rw [hr2]
  field_simp
  ring

end TauCeti
