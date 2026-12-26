/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.CorrelatedEquilibrium.Defs
public import TauCeti.GameTheory.PureNash
import TauCeti.GameTheory.MatrixGame
import TauCeti.GameTheory.PureNash.Existence

/-!
# Mixed Nash equilibria of finite games

In a finite game, the players `N` choose actions `A i`, and `u i a` is the utility of player `i`
at the action profile `a : ∀ i, A i`. A mixed profile `σ`, in which each `σ i` is a point of the
probability simplex `TauCeti.simplex (A i)`, is a Nash equilibrium if no player raises its
expected utility `TauCeti.expectedUtility u σ i` by changing its own mixed strategy. **Nash's
theorem** says that a finite game in which every player has an action has such an equilibrium.

A mixed Nash equilibrium is a pure Nash equilibrium of the game whose strategies are the points of
the simplices and whose payoffs are the expected utilities. These payoffs are continuous, and
linear in the strategy of each player, so existence is a case of the Debreu–Glicksberg–Fan
theorem `TauCeti.exists_isPureNashEquilibrium`.

## Main definitions

* `TauCeti.IsNash u σ`: the mixed profile `σ` is a Nash equilibrium of the game `u`.

## Main results

* `TauCeti.isNash_iff_pure`: a mixed profile is a Nash equilibrium exactly when no deviation to a
  pure strategy raises the expected utility of the deviating player.
* `TauCeti.isNash_pi_single_iff`: a profile of pure strategies is a mixed Nash equilibrium exactly
  when its action profile is a pure Nash equilibrium of `u`.
* `TauCeti.isNash_iff_forall_pos`: a mixed profile is a Nash equilibrium exactly when every action
  played with positive probability is a best response.
* `TauCeti.IsNash.expectedUtility_update_single_eq`: at a Nash equilibrium, every action played
  with positive probability earns the equilibrium payoff.
* `TauCeti.exists_isNash`: Nash's theorem.

The file ends with the equilibria of matching pennies and of the battle of the sexes, and with
the comparison with the equilibria of zero-sum matrix games in `Matrix.exists_mixedNash`.

## References

* J. Nash, *Non-cooperative games*, Ann. of Math. **54** (1951), 286–295, Theorem 1.
  Nash applies Brouwer's theorem to a map that shifts weight to the actions that
  improve on the current payoff. The proof here goes through Kakutani's theorem for the
  best-reply correspondence, as in J. Nash, *Equilibrium points in n-person games*, Proc. Natl.
  Acad. Sci. USA **36** (1950), 48–49.
-/

public section

open Finset Function

namespace TauCeti

variable {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]
  {u : N → (∀ i, A i) → ℝ} {σ : ∀ i, A i → ℝ}

/-- The profile `σ` is a mixed Nash equilibrium of the finite game with utilities `u`: each `σ i`
is a mixed strategy, and no player raises its expected utility by changing its own mixed strategy.
In other words, `σ` is a pure Nash equilibrium for the strategy sets `simplex (A i)` and the
expected utilities as payoffs. -/
def IsNash (u : N → (∀ i, A i) → ℝ) (σ : ∀ i, A i → ℝ) : Prop :=
  IsPureNashEquilibrium (fun i ↦ simplex (A i)) (fun i σ ↦ expectedUtility u σ i) σ

/-- A mixed Nash equilibrium is a pure Nash equilibrium for the strategy sets `simplex (A i)` and
the expected utilities as payoffs. -/
theorem isNash_iff_isPureNashEquilibrium : IsNash u σ ↔
    IsPureNashEquilibrium (fun i ↦ simplex (A i)) (fun i σ ↦ expectedUtility u σ i) σ :=
  Iff.rfl

/-- `σ` is a mixed Nash equilibrium exactly when each `σ i` is a mixed strategy and no deviation
of a player `i` to a mixed strategy `τ` gives it more than its expected utility at `σ`. -/
theorem isNash_iff : IsNash u σ ↔ (∀ i, σ i ∈ simplex (A i)) ∧
    ∀ i, ∀ τ ∈ simplex (A i), expectedUtility u (update σ i τ) i ≤ expectedUtility u σ i :=
  isNash_iff_isPureNashEquilibrium.trans isPureNashEquilibrium_iff

/-- The strategies of a mixed Nash equilibrium are mixed strategies. -/
theorem IsNash.mem_simplex (h : IsNash u σ) (i : N) : σ i ∈ simplex (A i) :=
  (isNash_iff.1 h).1 i

/-- At a mixed Nash equilibrium `σ`, the deviation of player `i` to a mixed strategy `τ` gives it
at most its expected utility at `σ`. -/
theorem IsNash.expectedUtility_update_le (h : IsNash u σ) {i : N} {τ : A i → ℝ}
    (hτ : τ ∈ simplex (A i)) : expectedUtility u (update σ i τ) i ≤ expectedUtility u σ i :=
  (isNash_iff.1 h).2 i τ hτ

section Pure

variable [∀ i, DecidableEq (A i)]

/-- **Pure deviations suffice.** `σ` is a mixed Nash equilibrium exactly when each `σ i` is a mixed
strategy and no deviation of a player `i` to a pure strategy `a` gives it more than its expected
utility at `σ`. -/
theorem isNash_iff_pure : IsNash u σ ↔ (∀ i, σ i ∈ simplex (A i)) ∧
    ∀ i a, expectedUtility u (update σ i (Pi.single a 1)) i ≤ expectedUtility u σ i := by
  refine isNash_iff.trans (and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_)
  rw [← forall_mem_simplex_dotProduct_le_iff]
  exact forall₂_congr fun τ _ ↦ by rw [expectedUtility_update_eq_dotProduct]

/-- The profile in which each player `j` plays the pure strategy `a j` is a mixed Nash equilibrium
exactly when the action profile `a` is a pure Nash equilibrium of `u`, with every action allowed. -/
@[simp]
theorem isNash_pi_single_iff {a : ∀ i, A i} : IsNash u (fun j ↦ Pi.single (a j) 1) ↔
    IsPureNashEquilibrium (fun _ ↦ Set.univ) u a := by
  have h (i : N) (b : A i) : update (fun j ↦ (Pi.single (a j) 1 : A j → ℝ)) i (Pi.single b 1) =
      fun j ↦ Pi.single (update a i b j) 1 :=
    funext fun j ↦ (apply_update (fun j c ↦ (Pi.single c 1 : A j → ℝ)) a i b j).symm
  simp only [isNash_iff_pure, single_mem_simplex, implies_true, true_and, h,
    expectedUtility_pi_single, isPureNashEquilibrium_univ_iff]

/-- `σ` is a mixed Nash equilibrium exactly when each `σ i` is a mixed strategy and every action
`a` with `0 < σ i a` is a best response of player `i` to `σ`: no action `b` earns more. -/
theorem isNash_iff_forall_pos : IsNash u σ ↔ (∀ i, σ i ∈ simplex (A i)) ∧
    ∀ i a, 0 < σ i a → ∀ b, expectedUtility u (update σ i (Pi.single b 1)) i ≤
      expectedUtility u (update σ i (Pi.single a 1)) i := by
  refine isNash_iff_pure.trans (and_congr_right fun hσ ↦ forall_congr' fun i ↦ ?_)
  rw [expectedUtility_eq_dotProduct u σ i i]
  refine ⟨fun h a ha ↦ le_of_forall_le_dotProduct (hσ i) h ha, fun h ↦ ?_⟩
  refine forall_mem_simplex_dotProduct_le_iff.1 fun τ hτ ↦ ?_
  simpa only [add_zero] using
    dotProduct_le_dotProduct_add_of_forall_pos (hσ i) hτ (ε := 0) (by simpa only [add_zero] using h)

/-- **Support equalization.** At a mixed Nash equilibrium `σ`, every action `a` that player `i`
plays with positive probability earns the expected utility of player `i` at `σ`. -/
theorem IsNash.expectedUtility_update_single_eq (h : IsNash u σ) {i : N} {a : A i}
    (ha : 0 < σ i a) :
    expectedUtility u (update σ i (Pi.single a 1)) i = expectedUtility u σ i := by
  refine (h.expectedUtility_update_le (single_mem_simplex a)).antisymm ?_
  rw [expectedUtility_eq_dotProduct u σ i i]
  exact dotProduct_le_of_mem_simplex (h.mem_simplex i) ((isNash_iff_forall_pos.1 h).2 i a ha)

end Pure

/-- **Nash's theorem.** Every game with finitely many players, each with a finite nonempty set of
actions, has a mixed Nash equilibrium. -/
theorem exists_isNash [∀ i, Nonempty (A i)] (u : N → (∀ i, A i) → ℝ) : ∃ σ, IsNash u σ := by
  classical
  simp only [isNash_iff_isPureNashEquilibrium]
  refine exists_isPureNashEquilibrium (fun i ↦ isCompact_simplex (A i))
    (fun i ↦ simplex_nonempty (A i)) (fun i ↦ (continuous_expectedUtility u i).continuousOn)
    fun i s _ ↦ ?_
  -- The payoff is linear in the player's own strategy.
  have h : (fun τ ↦ expectedUtility u (update s i τ) i) =
      (dotProductBilin ℝ ℝ).flip fun c ↦ expectedUtility u (update s i (Pi.single c 1)) i :=
    funext fun τ ↦ by
      rw [LinearMap.flip_apply, dotProductBilin_apply_apply, expectedUtility_update_eq_dotProduct]
  rw [h]
  exact (LinearMap.concaveOn _ (convex_simplex (A i))).quasiconcaveOn

/-! ### Examples -/

/-- Without players, the only profile is an equilibrium. -/
example [IsEmpty N] : IsNash u σ :=
  isNash_iff.2 ⟨isEmptyElim, isEmptyElim⟩

/-- If some player has no action, there is no equilibrium. -/
example {i : N} [IsEmpty (A i)] : ¬ IsNash u σ :=
  fun h ↦ not_isEmpty_of_nonempty (A i) (h := nonempty_of_mem_simplex (h.mem_simplex i)) ‹_›

section TwoPlayers

open Matrix

/-- In a game of two players with payoff matrices `M 0` and `M 1`, the expected utility of player
`i` is `(M i).payoff (σ 0) (σ 1)`. -/
example {A : Fin 2 → Type*} [∀ i, Fintype (A i)] (M : Fin 2 → Matrix (A 0) (A 1) ℝ)
    (σ : ∀ i, A i → ℝ) (i : Fin 2) :
    expectedUtility (fun i a ↦ M i (a 0) (a 1)) σ i = (M i).payoff (σ 0) (σ 1) := by
  simp [expectedUtility_fin_two, payoff_eq_sum, mul_right_comm]

/-- The equilibria of the zero-sum game in which player `0` receives `M` and player `1` pays it
are the pairs of mixed strategies of `Matrix.exists_mixedNash`. -/
example {A : Fin 2 → Type*} [∀ i, Fintype (A i)] (M : Matrix (A 0) (A 1) ℝ) (σ : ∀ i, A i → ℝ) :
    IsNash (fun i a ↦ ![M, -M] i (a 0) (a 1)) σ ↔
      (σ 0 ∈ simplex (A 0) ∧ σ 1 ∈ simplex (A 1)) ∧
        (∀ x ∈ simplex (A 0), M.payoff x (σ 1) ≤ M.payoff (σ 0) (σ 1)) ∧
          ∀ y ∈ simplex (A 1), M.payoff (σ 0) (σ 1) ≤ M.payoff (σ 0) y := by
  simp [isNash_iff, Fin.forall_fin_two, expectedUtility_fin_two, payoff_eq_sum, mul_right_comm]

/-- In a game of two players with two actions each and payoff matrices `M 0` and `M 1`, a pair of
mixed strategies is an equilibrium exactly when each action played with positive probability earns
at least as much as the other action of the same player. -/
private theorem isNash_two_actions_iff (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    {σ : Fin 2 → Fin 2 → ℝ} : IsNash (fun i a ↦ M i (a 0) (a 1)) σ ↔
      (∀ i, σ i ∈ simplex (Fin 2)) ∧
      (∀ a, 0 < σ 0 a → ∀ b, σ 1 0 * M 0 b 0 + σ 1 1 * M 0 b 1 ≤
        σ 1 0 * M 0 a 0 + σ 1 1 * M 0 a 1) ∧
      ∀ a, 0 < σ 1 a → ∀ b, σ 0 0 * M 1 0 b + σ 0 1 * M 1 1 b ≤
        σ 0 0 * M 1 0 a + σ 0 1 * M 1 1 a := by
  simp [isNash_iff_forall_pos, expectedUtility_fin_two, Fin.forall_fin_two, Fin.sum_univ_two]

/-- Matching pennies: the only equilibrium has both players mix uniformly. In particular no pure
profile is an equilibrium. -/
example (σ : Fin 2 → Fin 2 → ℝ) :
    IsNash (fun i a ↦ ![!![1, -1; -1, 1], !![-1, 1; 1, -1]] i (a 0) (a 1)) σ ↔
      ∀ i a, σ i a = 1 / 2 := by
  simp only [isNash_two_actions_iff, mem_simplex_iff, Fin.forall_fin_two, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  grind

/-- The battle of the sexes has exactly three equilibria: both players play their first action,
both play their second action, or both mix, each playing its preferred action with
probability `2 / 3`. -/
example (σ : Fin 2 → Fin 2 → ℝ) :
    IsNash (fun i a ↦ ![!![2, 0; 0, 1], !![1, 0; 0, 2]] i (a 0) (a 1)) σ ↔
      σ = ![![1, 0], ![1, 0]] ∨ σ = ![![0, 1], ![0, 1]] ∨
        σ = ![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]] := by
  simp only [isNash_two_actions_iff, mem_simplex_iff, funext_iff, Fin.forall_fin_two,
    Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  grind

end TwoPlayers

end TauCeti
