/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.MatrixGame
public import TauCeti.GameTheory.SequenceForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kuhn's three-card poker

Two players ante `1` each and are dealt one card each from a deck of three, `0 < 1 < 2` (jack,
queen, king), each of the six deals having probability `1/6`. The first player checks or bets `1`.

* After a check, the second player checks, and the higher card wins the antes, or bets `1`; the
  first player then folds, losing the ante, or calls, and the higher card wins `2`.
* After a bet, the second player folds, losing the ante, or calls, and the higher card wins `2`.

Each player has six decision points, `TauCeti.KuhnPoint`: `inl c` is the first player's opening
decision, or the second player's decision after a check, with the card `c`; `inr c` is the decision
of either player after the opponent has bet. Action `0` is to check or fold, and action `1` is to
bet or call. This file writes the game in sequence form and computes its value.

## Main definitions

* `TauCeti.kuhnParent₁`, `TauCeti.kuhnParent₂`: the parent maps of the two decision processes. The
  first player's second decision follows a check, and all others are at the start.
* `TauCeti.kuhnPayoff`: the payoff matrix to the first player. By
  `TauCeti.payoff_kuhnPayoff_of_isSequenceForm`, it gives the expected winnings
  `TauCeti.kuhnWinnings`, averaged over the deals, of behavioral strategies.
* `TauCeti.kuhnBehavior₁ α`, `TauCeti.kuhnBehavior₂`: equilibrium strategies of the two players,
  with sequence forms `TauCeti.kuhnStrategy₁ α`, `TauCeti.kuhnStrategy₂`. The first player bluffs
  with the jack with probability `α`, for any `α ∈ [0, 1/3]`.

## Main results

* `TauCeti.neg_one_div_eighteen_le_payoff_kuhnStrategy₁`: `kuhnStrategy₁ α` guarantees the first
  player `-1/18`, for `α ∈ [0, 1/3]`.
* `TauCeti.payoff_kuhnStrategy₂_le_neg_one_div_eighteen`: `kuhnStrategy₂` holds the first player to
  `-1/18`.
* `TauCeti.kuhnPoker_value`: the value of the game for the first player is `-1/18`.

## References

* H. W. Kuhn, *A simplified two-person poker*, Contributions to the Theory of Games I, Annals of
  Mathematics Studies **24**, Princeton University Press, 1950, 97–103.
* D. Koller, N. Megiddo and B. von Stengel, *Fast algorithms for finding randomized strategies
  in game trees*, STOC 1994, 750–759, for the sequence form.
-/

public section

open Finset Matrix

namespace TauCeti

/-! ### The game -/

/-- The decision points of either player in Kuhn poker: `inl c` is the decision with the card `c`
when the opponent has not bet, and `inr c` the decision with the card `c` after the opponent has
bet. At each of them, action `0` is to check or fold and action `1` to bet or call. -/
abbrev KuhnPoint := Fin 3 ⊕ Fin 3

/-- The sequences of either player in Kuhn poker. -/
abbrev KuhnSeq := Option (Σ _ : KuhnPoint, Fin 2)

/-- The first player's parent map in Kuhn poker: the opening decision is at the start, and the
decision after the opponent's bet follows the player's own check with the same card. -/
def kuhnParent₁ : KuhnPoint → KuhnSeq
  | .inl _ => none
  | .inr c => some ⟨.inl c, 0⟩

@[simp]
theorem kuhnParent₁_inl (c : Fin 3) : kuhnParent₁ (.inl c) = none := (rfl)

@[simp]
theorem kuhnParent₁_inr (c : Fin 3) : kuhnParent₁ (.inr c) = some ⟨.inl c, 0⟩ := (rfl)

/-- The second player's parent map in Kuhn poker: the player moves once, so every decision is at
the start. -/
def kuhnParent₂ : KuhnPoint → KuhnSeq := fun _ ↦ none

@[simp]
theorem kuhnParent₂_apply (j : KuhnPoint) : kuhnParent₂ j = none := (rfl)

/-- The first player's decision process is a forest: the opening decision has rank `0` and the
second decision rank `1`. -/
theorem kuhnParent₁_rank (j j' : KuhnPoint) (a : Fin 2) (h : kuhnParent₁ j = some ⟨j', a⟩) :
    Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) j' < (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) j : ℕ) := by
  rcases j with c | c
  · simp at h
  · obtain ⟨rfl, _⟩ : Sum.inl c = j' ∧ _ := by simpa using h
    simp

/-- The second player's decision process is a forest, for any rank. -/
theorem kuhnParent₂_rank (ρ : KuhnPoint → ℕ) (j j' : KuhnPoint) (a : Fin 2)
    (h : kuhnParent₂ j = some ⟨j', a⟩) : ρ j' < ρ j := by
  simp at h

/-- The sign of a showdown for a player holding `c₁` against `c₂`: `1` if `c₁` is the higher card,
and `-1` otherwise. -/
def kuhnWin (c₁ c₂ : Fin 3) : ℝ := if c₂ < c₁ then 1 else -1

theorem kuhnWin_def (c₁ c₂ : Fin 3) : kuhnWin c₁ c₂ = if c₂ < c₁ then 1 else -1 := (rfl)

/-- The payoff matrix of Kuhn poker in sequence form, to the first player. The entry at a pair of
sequences that end the game together is `1/6` times the first player's winnings, when the two cards
differ; all other entries are `0`. -/
noncomputable def kuhnPayoff : Matrix KuhnSeq KuhnSeq ℝ
  | some ⟨.inl c₁, a₁⟩, some ⟨.inl c₂, a₂⟩ =>
      if c₁ ≠ c₂ ∧ a₁ = 0 ∧ a₂ = 0 then kuhnWin c₁ c₂ / 6 else 0
  | some ⟨.inr c₁, a₁⟩, some ⟨.inl c₂, a₂⟩ =>
      if c₁ ≠ c₂ ∧ a₂ = 1 then (if a₁ = 0 then -1 / 6 else 2 * kuhnWin c₁ c₂ / 6) else 0
  | some ⟨.inl c₁, a₁⟩, some ⟨.inr c₂, a₂⟩ =>
      if c₁ ≠ c₂ ∧ a₁ = 1 then (if a₂ = 0 then 1 / 6 else 2 * kuhnWin c₁ c₂ / 6) else 0
  | _, _ => 0

@[simp]
theorem kuhnPayoff_none_left (s : KuhnSeq) : kuhnPayoff none s = 0 := by
  simp [kuhnPayoff]

@[simp]
theorem kuhnPayoff_none_right (s : KuhnSeq) : kuhnPayoff s none = 0 := by
  rcases s with _ | ⟨_ | _, _⟩ <;> simp [kuhnPayoff]

/-- After two checks, the higher card wins `1`. -/
theorem kuhnPayoff_inl_inl (c₁ c₂ : Fin 3) (a₁ a₂ : Fin 2) :
    kuhnPayoff (some ⟨.inl c₁, a₁⟩) (some ⟨.inl c₂, a₂⟩) =
      if c₁ ≠ c₂ ∧ a₁ = 0 ∧ a₂ = 0 then kuhnWin c₁ c₂ / 6 else 0 := by
  simp [kuhnPayoff]

/-- After a check and a bet, the first player folds and loses `1`, or calls and the higher card
wins `2`. -/
theorem kuhnPayoff_inr_inl (c₁ c₂ : Fin 3) (a₁ a₂ : Fin 2) :
    kuhnPayoff (some ⟨.inr c₁, a₁⟩) (some ⟨.inl c₂, a₂⟩) =
      if c₁ ≠ c₂ ∧ a₂ = 1 then (if a₁ = 0 then -1 / 6 else 2 * kuhnWin c₁ c₂ / 6) else 0 := by
  simp [kuhnPayoff]

/-- After a bet, the second player folds and loses `1`, or calls and the higher card wins `2`. -/
theorem kuhnPayoff_inl_inr (c₁ c₂ : Fin 3) (a₁ a₂ : Fin 2) :
    kuhnPayoff (some ⟨.inl c₁, a₁⟩) (some ⟨.inr c₂, a₂⟩) =
      if c₁ ≠ c₂ ∧ a₁ = 1 then (if a₂ = 0 then 1 / 6 else 2 * kuhnWin c₁ c₂ / 6) else 0 := by
  simp [kuhnPayoff]

/-- The two players cannot both face a bet. -/
@[simp]
theorem kuhnPayoff_inr_inr (c₁ c₂ : Fin 3) (a₁ a₂ : Fin 2) :
    kuhnPayoff (some ⟨.inr c₁, a₁⟩) (some ⟨.inr c₂, a₂⟩) = 0 := by
  simp [kuhnPayoff]

/-- The expected payoff as a sum over the pairs of cards. -/
private theorem payoff_kuhnPayoff_eq_sum (x y : KuhnSeq → ℝ) :
    kuhnPayoff.payoff x y = ∑ c₁, ∑ c₂, if c₁ = c₂ then 0 else
      (x (some ⟨.inl c₁, 0⟩) * kuhnWin c₁ c₂ * y (some ⟨.inl c₂, 0⟩) -
        x (some ⟨.inr c₁, 0⟩) * y (some ⟨.inl c₂, 1⟩) +
        2 * x (some ⟨.inr c₁, 1⟩) * kuhnWin c₁ c₂ * y (some ⟨.inl c₂, 1⟩) +
        x (some ⟨.inl c₁, 1⟩) * y (some ⟨.inr c₂, 0⟩) +
        2 * x (some ⟨.inl c₁, 1⟩) * kuhnWin c₁ c₂ * y (some ⟨.inr c₂, 1⟩)) / 6 := by
  simp only [payoff_eq_sum, Fintype.sum_option, Fintype.sum_sigma, Fintype.sum_sum_type,
    kuhnPayoff_none_left, kuhnPayoff_none_right, kuhnPayoff_inr_inr, mul_zero, zero_mul,
    sum_const_zero, zero_add, add_zero, Fin.sum_univ_two, kuhnPayoff_inl_inl, kuhnPayoff_inr_inl,
    kuhnPayoff_inl_inr, ← sum_add_distrib]
  refine sum_congr rfl fun c₁ _ ↦ sum_congr rfl fun c₂ _ ↦ ?_
  by_cases h : c₁ = c₂
  · simp [h]
  · simp [h]
    ring

/-- The first player's expected winnings in Kuhn poker when the cards `c₁` and `c₂` are dealt and
the players use the behavioral strategies `b₁` and `b₂`, computed along the game: check–check,
check–bet–fold, check–bet–call, bet–fold and bet–call. -/
def kuhnWinnings (b₁ b₂ : KuhnPoint → Fin 2 → ℝ) (c₁ c₂ : Fin 3) : ℝ :=
  b₁ (.inl c₁) 0 * (b₂ (.inl c₂) 0 * kuhnWin c₁ c₂ +
      b₂ (.inl c₂) 1 * (b₁ (.inr c₁) 0 * -1 + b₁ (.inr c₁) 1 * (2 * kuhnWin c₁ c₂))) +
    b₁ (.inl c₁) 1 * (b₂ (.inr c₂) 0 * 1 + b₂ (.inr c₂) 1 * (2 * kuhnWin c₁ c₂))

theorem kuhnWinnings_def (b₁ b₂ : KuhnPoint → Fin 2 → ℝ) (c₁ c₂ : Fin 3) :
    kuhnWinnings b₁ b₂ c₁ c₂ =
      b₁ (.inl c₁) 0 * (b₂ (.inl c₂) 0 * kuhnWin c₁ c₂ +
          b₂ (.inl c₂) 1 * (b₁ (.inr c₁) 0 * -1 + b₁ (.inr c₁) 1 * (2 * kuhnWin c₁ c₂))) +
        b₁ (.inl c₁) 1 * (b₂ (.inr c₂) 0 * 1 + b₂ (.inr c₂) 1 * (2 * kuhnWin c₁ c₂)) :=
  (rfl)

/-- The payoff matrix `TauCeti.kuhnPayoff` represents Kuhn poker: at the sequence forms of two
behavioral strategies, the payoff is the average of the first player's expected winnings over the
six deals of two different cards. -/
theorem payoff_kuhnPayoff_of_isSequenceForm {b₁ b₂ : KuhnPoint → Fin 2 → ℝ} {x y : KuhnSeq → ℝ}
    (hx : IsSequenceForm kuhnParent₁ b₁ x) (hy : IsSequenceForm kuhnParent₂ b₂ y) :
    kuhnPayoff.payoff x y = (∑ c₁, ∑ c₂ with c₂ ≠ c₁, kuhnWinnings b₁ b₂ c₁ c₂) / 6 := by
  rw [payoff_kuhnPayoff_eq_sum, sum_div]
  refine sum_congr rfl fun c₁ _ ↦ ?_
  rw [sum_filter, sum_div]
  refine sum_congr rfl fun c₂ _ ↦ ?_
  by_cases h : c₁ = c₂
  · simp [h]
  · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, ite_true, ite_false, hx.apply_some,
      hy.apply_some, kuhnParent₁_inl, kuhnParent₁_inr, kuhnParent₂_apply, hx.apply_none,
      hy.apply_none, kuhnWinnings_def]
    ring

/-! ### Equilibrium strategies -/

/-- Strategies of the first player in Kuhn poker, with a parameter `α`. The player bets the jack
with probability `α`, the queen never and the king with probability `3 * α`; after a check and a
bet, the player never calls with the jack, calls with the queen with probability `α + 1/3` and
always calls with the king. These weights are probabilities for `α ∈ [0, 1/3]`. -/
noncomputable def kuhnBehavior₁ (α : ℝ) : KuhnPoint → Fin 2 → ℝ
  | .inl c => ![1 - ![α, 0, 3 * α] c, ![α, 0, 3 * α] c]
  | .inr c => ![1 - ![0, α + 1 / 3, 1] c, ![0, α + 1 / 3, 1] c]

/-- The behavioral strategy of the second player in Kuhn poker that bets after a check with the
jack with probability `1/3`, with the queen never and with the king always, and calls a bet with the
jack never, with the queen with probability `1/3` and with the king always. -/
noncomputable def kuhnBehavior₂ : KuhnPoint → Fin 2 → ℝ
  | .inl c => ![1 - ![1 / 3, 0, 1] c, ![1 / 3, 0, 1] c]
  | .inr c => ![1 - ![0, 1 / 3, 1] c, ![0, 1 / 3, 1] c]

@[simp]
theorem kuhnBehavior₁_inl (α : ℝ) (c : Fin 3) :
    kuhnBehavior₁ α (.inl c) = ![1 - ![α, 0, 3 * α] c, ![α, 0, 3 * α] c] := (rfl)

@[simp]
theorem kuhnBehavior₁_inr (α : ℝ) (c : Fin 3) :
    kuhnBehavior₁ α (.inr c) = ![1 - ![0, α + 1 / 3, 1] c, ![0, α + 1 / 3, 1] c] := (rfl)

@[simp]
theorem kuhnBehavior₂_inl (c : Fin 3) :
    kuhnBehavior₂ (.inl c) = ![1 - ![1 / 3, 0, 1] c, ![1 / 3, 0, 1] c] := (rfl)

@[simp]
theorem kuhnBehavior₂_inr (c : Fin 3) :
    kuhnBehavior₂ (.inr c) = ![1 - ![0, 1 / 3, 1] c, ![0, 1 / 3, 1] c] := (rfl)

/-- For `α ∈ [0, 1/3]`, the weights `kuhnBehavior₁ α` are a behavioral strategy. -/
theorem kuhnBehavior₁_mem_simplex {α : ℝ} (hα : α ∈ Set.Icc 0 (1 / 3)) (j : KuhnPoint) :
    kuhnBehavior₁ α j ∈ simplex (Fin 2) := by
  obtain ⟨h0, h1⟩ := hα
  rcases j with c | c
  · rw [kuhnBehavior₁_inl]
    exact vec_one_sub_mem_simplex_iff.2 ⟨by fin_cases c <;> simp <;> linarith,
      by fin_cases c <;> simp <;> linarith⟩
  · rw [kuhnBehavior₁_inr]
    exact vec_one_sub_mem_simplex_iff.2 ⟨by fin_cases c <;> simp; linarith,
      by fin_cases c <;> simp; linarith⟩

/-- The weights `kuhnBehavior₂` are a behavioral strategy. -/
theorem kuhnBehavior₂_mem_simplex (j : KuhnPoint) : kuhnBehavior₂ j ∈ simplex (Fin 2) := by
  rcases j with c | c
  · rw [kuhnBehavior₂_inl]
    exact vec_one_sub_mem_simplex_iff.2 ⟨by fin_cases c <;> simp, by fin_cases c <;> norm_num⟩
  · rw [kuhnBehavior₂_inr]
    exact vec_one_sub_mem_simplex_iff.2 ⟨by fin_cases c <;> simp, by fin_cases c <;> norm_num⟩

/-- The sequence form of the first player's strategy `TauCeti.kuhnBehavior₁ α`. -/
noncomputable def kuhnStrategy₁ (α : ℝ) : KuhnSeq → ℝ
  | none => 1
  | some ⟨.inl c, a⟩ => kuhnBehavior₁ α (.inl c) a
  | some ⟨.inr c, a⟩ => kuhnBehavior₁ α (.inl c) 0 * kuhnBehavior₁ α (.inr c) a

/-- The sequence form of the second player's strategy `TauCeti.kuhnBehavior₂`. -/
noncomputable def kuhnStrategy₂ : KuhnSeq → ℝ
  | none => 1
  | some ⟨j, a⟩ => kuhnBehavior₂ j a

@[simp]
theorem kuhnStrategy₁_none (α : ℝ) : kuhnStrategy₁ α none = 1 := (rfl)

@[simp]
theorem kuhnStrategy₁_inl (α : ℝ) (c : Fin 3) (a : Fin 2) :
    kuhnStrategy₁ α (some ⟨.inl c, a⟩) = kuhnBehavior₁ α (.inl c) a := (rfl)

@[simp]
theorem kuhnStrategy₁_inr (α : ℝ) (c : Fin 3) (a : Fin 2) :
    kuhnStrategy₁ α (some ⟨.inr c, a⟩) =
      kuhnBehavior₁ α (.inl c) 0 * kuhnBehavior₁ α (.inr c) a := (rfl)

@[simp]
theorem kuhnStrategy₂_none : kuhnStrategy₂ none = 1 := (rfl)

@[simp]
theorem kuhnStrategy₂_some (j : KuhnPoint) (a : Fin 2) :
    kuhnStrategy₂ (some ⟨j, a⟩) = kuhnBehavior₂ j a := (rfl)

/-- `kuhnStrategy₁ α` is the sequence form of `kuhnBehavior₁ α`. -/
theorem isSequenceForm_kuhnStrategy₁ (α : ℝ) :
    IsSequenceForm kuhnParent₁ (kuhnBehavior₁ α) (kuhnStrategy₁ α) where
  apply_none := by simp
  apply_some j a := by rcases j with c | c <;> simp

/-- `kuhnStrategy₂` is the sequence form of `kuhnBehavior₂`. -/
theorem isSequenceForm_kuhnStrategy₂ :
    IsSequenceForm kuhnParent₂ kuhnBehavior₂ kuhnStrategy₂ where
  apply_none := by simp
  apply_some j a := by simp

/-- For `α ∈ [0, 1/3]`, `kuhnStrategy₁ α` lies in the first player's sequence-form polytope. -/
theorem kuhnStrategy₁_mem {α : ℝ} (hα : α ∈ Set.Icc 0 (1 / 3)) :
    kuhnStrategy₁ α ∈ sequenceFormPolytope kuhnParent₁ :=
  (isSequenceForm_kuhnStrategy₁ α).mem_sequenceFormPolytope kuhnParent₁_rank
    fun j ↦ simplex_def (Fin 2) ▸ kuhnBehavior₁_mem_simplex hα j

/-- `kuhnStrategy₂` lies in the second player's sequence-form polytope. -/
theorem kuhnStrategy₂_mem : kuhnStrategy₂ ∈ sequenceFormPolytope kuhnParent₂ :=
  isSequenceForm_kuhnStrategy₂.mem_sequenceFormPolytope (kuhnParent₂_rank 0)
    fun j ↦ simplex_def (Fin 2) ▸ kuhnBehavior₂_mem_simplex j

/-! ### The value -/

/-- For every `α ∈ [0, 1/3]`, the strategy `kuhnStrategy₁ α` guarantees the first player at least
`-1/18` in Kuhn poker. -/
theorem neg_one_div_eighteen_le_payoff_kuhnStrategy₁ {α : ℝ} (hα : α ∈ Set.Icc 0 (1 / 3))
    {y : KuhnSeq → ℝ} (hy : y ∈ sequenceFormPolytope kuhnParent₂) :
    -1 / 18 ≤ kuhnPayoff.payoff (kuhnStrategy₁ α) y := by
  obtain ⟨h0, h1⟩ := hα
  obtain ⟨hy1, hy0, hysum⟩ := mem_sequenceFormPolytope.1 hy
  simp only [kuhnParent₂_apply, hy1, Fin.sum_univ_two] at hysum
  have h1' : 0 ≤ 1 - 3 * α := by linarith
  -- The deviations of the second player that lose against `kuhnStrategy₁ α`: betting with the
  -- queen, checking with the king, calling with the jack and folding with the king.
  have hQ := mul_nonneg h1' (hy0 (some ⟨.inl 1, 1⟩))
  have hK := mul_nonneg h0 (hy0 (some ⟨.inl 2, 0⟩))
  have hJ := mul_nonneg h0 (hy0 (some ⟨.inr 0, 1⟩))
  have hK' := mul_nonneg h0 (hy0 (some ⟨.inr 2, 0⟩))
  have hK0 := hy0 (some ⟨.inl 2, 0⟩)
  have e (j : KuhnPoint) : y (some ⟨j, 1⟩) = 1 - y (some ⟨j, 0⟩) := by linarith [hysum j]
  simp only [e] at hQ hJ
  simp [payoff_kuhnPayoff_eq_sum, Fin.sum_univ_three, kuhnWin_def, e]
  linarith

/-- The strategy `kuhnStrategy₂` of the second player holds the first player to at most `-1/18` in
Kuhn poker. -/
theorem payoff_kuhnStrategy₂_le_neg_one_div_eighteen {x : KuhnSeq → ℝ}
    (hx : x ∈ sequenceFormPolytope kuhnParent₁) :
    kuhnPayoff.payoff x kuhnStrategy₂ ≤ -1 / 18 := by
  obtain ⟨hx1, hx0, hxsum⟩ := mem_sequenceFormPolytope.1 hx
  have hl (c : Fin 3) : x (some ⟨.inl c, 0⟩) + x (some ⟨.inl c, 1⟩) = 1 := by
    simpa [hx1] using hxsum (.inl c)
  have hr (c : Fin 3) :
      x (some ⟨.inr c, 0⟩) + x (some ⟨.inr c, 1⟩) = x (some ⟨.inl c, 0⟩) := by
    simpa using hxsum (.inr c)
  simp [payoff_kuhnPayoff_eq_sum, Fin.sum_univ_three, kuhnWin_def]
  -- The deviations of the first player that lose against `kuhnStrategy₂`: calling with the jack,
  -- betting with the queen and folding with the king.
  linarith [hl 0, hl 1, hl 2, hr 0, hr 1, hr 2, hx0 (some ⟨.inr 0, 1⟩), hx0 (some ⟨.inl 1, 1⟩),
    hx0 (some ⟨.inr 2, 0⟩)]

/-- For every `α`, the vectors `kuhnStrategy₁ α` and `kuhnStrategy₂` played against each other give
the first player `-1/18`. -/
@[simp]
theorem payoff_kuhnStrategy₁_kuhnStrategy₂ (α : ℝ) :
    kuhnPayoff.payoff (kuhnStrategy₁ α) kuhnStrategy₂ = -1 / 18 := by
  simp [payoff_kuhnPayoff_eq_sum, Fin.sum_univ_three, kuhnWin_def]
  ring

/-- **The value of Kuhn poker** for the first player is `-1/18`: this is the maximin
payoff over the two sequence-form polytopes. -/
theorem kuhnPoker_value :
    ⨆ x : sequenceFormPolytope kuhnParent₁, ⨅ y : sequenceFormPolytope kuhnParent₂,
      kuhnPayoff.payoff x y = -1 / 18 := by
  have hα : (0 : ℝ) ∈ Set.Icc 0 (1 / 3) := by norm_num
  have h := payoff_kuhnStrategy₁_kuhnStrategy₂ 0
  rw [kuhnPayoff.iSup_iInf_payoff_eq_payoff_of_isBounded
    (isCompact_sequenceFormPolytope (kuhnParent₂_rank 0)).isBounded (kuhnStrategy₁_mem hα)
    kuhnStrategy₂_mem, h]
  · exact fun x hx ↦ h ▸ payoff_kuhnStrategy₂_le_neg_one_div_eighteen hx
  · exact fun y hy ↦ h ▸ neg_one_div_eighteen_le_payoff_kuhnStrategy₁ hα hy

/-! ### Entries of the payoff matrix -/

/-- The king bets and the jack calls: the first player wins `2`, with probability `1/6`. -/
example : kuhnPayoff (some ⟨.inl 2, 1⟩) (some ⟨.inr 0, 1⟩) = 2 / 6 := by
  norm_num [kuhnPayoff_inl_inr, kuhnWin_def]

/-- Both players check, and the jack loses the ante to the queen. -/
example : kuhnPayoff (some ⟨.inl 0, 0⟩) (some ⟨.inl 1, 0⟩) = -1 / 6 := by
  norm_num [kuhnPayoff_inl_inl, kuhnWin_def]

/-- The jack checks and then folds to the bet of the king, losing the ante. -/
example : kuhnPayoff (some ⟨.inr 0, 0⟩) (some ⟨.inl 2, 1⟩) = -1 / 6 := by
  norm_num [kuhnPayoff_inr_inl]

end TauCeti
