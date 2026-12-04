/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Veto
import Mathlib.Tactic.Linarith

/-!
# Weighted voting games

A coalition wins a weighted voting game when the sum of its players' weights meets a quota.
Nonnegative weights make the worth function monotone; a positive quota no larger than the
total weight makes it a simple game. Increasing a player's weight relative to another player's
weight makes that player at least as desirable in every coalition containing neither.

A player has veto power exactly when the other players' total weight is below the quota.
When the grand coalition wins, the core is nonempty exactly when some player has this
property, and the core is the convex hull of the corresponding unit payoff vectors.

The worth function is defined for arbitrary real weights and quotas. Positivity assumptions
are imposed only on the results that use them, allowing the evaluation lemmas to handle
degenerate quotas as well.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*}

/-- The zero-one worth function in which a coalition wins when its total weight meets `q`. -/
noncomputable def weightedVotingGame (q : ℝ) (p : ι → ℝ) (S : Finset ι) : ℝ := by
  classical
  exact if q ≤ ∑ i ∈ S, p i then 1 else 0

/-- Evaluation of a weighted voting game at a coalition. -/
theorem weightedVotingGame_apply (q : ℝ) (p : ι → ℝ) (S : Finset ι) :
    weightedVotingGame q p S = if q ≤ ∑ i ∈ S, p i then 1 else 0 := (rfl)

/-- Winning coalitions are precisely those meeting the quota. -/
@[simp]
theorem weightedVotingGame_eq_one_iff (q : ℝ) (p : ι → ℝ) (S : Finset ι) :
    weightedVotingGame q p S = 1 ↔ q ≤ ∑ i ∈ S, p i := by
  classical
  simp [weightedVotingGame_apply]

/-- Losing coalitions are precisely those whose total weight is strictly below the quota. -/
@[simp]
theorem weightedVotingGame_eq_zero_iff (q : ℝ) (p : ι → ℝ) (S : Finset ι) :
    weightedVotingGame q p S = 0 ↔ ∑ i ∈ S, p i < q := by
  classical
  simp [weightedVotingGame_apply]

/-- Every coalition has worth zero or one, regardless of the weights or quota. -/
theorem weightedVotingGame_eq_zero_or_eq_one (q : ℝ) (p : ι → ℝ) (S : Finset ι) :
    weightedVotingGame q p S = 0 ∨ weightedVotingGame q p S = 1 := by
  classical
  simp only [weightedVotingGame_apply]
  split_ifs <;> simp

/-- Nonnegative player weights make the weighted voting worth function monotone. -/
theorem monotone_weightedVotingGame (q : ℝ) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    Monotone (weightedVotingGame q p) := by
  intro S T hST
  have hsum : ∑ i ∈ S, p i ≤ ∑ i ∈ T, p i :=
    sum_le_sum_of_subset_of_nonneg hST (fun i _ _ ↦ hp i)
  classical
  simp only [weightedVotingGame_apply]
  split_ifs <;> grind

/-- Replacing a player by one of greater weight cannot lower a coalition's worth.
The coalition must contain neither player; the other weights need not be nonnegative. -/
theorem weightedVotingGame_insert_le_insert [DecidableEq ι] (q : ℝ) (p : ι → ℝ)
    {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (hij : p i ≤ p j) :
    weightedVotingGame q p (insert i S) ≤ weightedVotingGame q p (insert j S) := by
  classical
  simp only [weightedVotingGame_apply, sum_insert hi, sum_insert hj]
  split_ifs <;> grind

variable [Fintype ι]

/-- A player has veto power precisely when the total weight of all the other players is
below the quota. This also describes the cases where every coalition wins or every coalition
loses. -/
theorem mem_vetoPlayers_weightedVotingGame_iff (q : ℝ) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (i : ι) :
    i ∈ vetoPlayers (weightedVotingGame q p) ↔ (∑ j, p j) - p i < q := by
  classical
  have herase : ∑ j ∈ univ.erase i, p j = (∑ j, p j) - p i := by
    have h := sum_erase_add univ p (mem_univ i)
    linarith
  rw [← herase, mem_vetoPlayers]
  constructor
  · intro hi
    by_contra hq
    have hwin : weightedVotingGame q p (univ.erase i) = 1 := by
      simpa using le_of_not_gt hq
    simpa using hi (univ.erase i) hwin
  · intro hq S hwin
    by_contra hi
    have hS : S ⊆ univ.erase i := fun j hj ↦ mem_erase.mpr ⟨by grind, mem_univ j⟩
    have hsum := sum_le_sum_of_subset_of_nonneg hS (fun j _ _ ↦ hp j)
    have hwin' := (weightedVotingGame_eq_one_iff q p S).mp hwin
    linarith

/-- With a winning grand coalition, the core is nonempty exactly when some player can
prevent the other players from reaching the quota. -/
theorem core_weightedVotingGame_nonempty_iff (q : ℝ) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : q ≤ ∑ i, p i) :
    (core (weightedVotingGame q p)).Nonempty ↔ ∃ i, (∑ j, p j) - p i < q := by
  rw [core_nonempty_iff_vetoPlayers_nonempty
    (weightedVotingGame_eq_zero_or_eq_one q p) (by simpa using hq)]
  simp only [Set.Nonempty, mem_vetoPlayers_weightedVotingGame_iff q hp]

/-- The core of a weighted voting game with winning grand coalition is the convex hull
of the unit payoffs to players whose removal makes the quota unattainable. -/
theorem core_weightedVotingGame_eq_convexHull [DecidableEq ι] (q : ℝ) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : q ≤ ∑ i, p i) :
    core (weightedVotingGame q p) =
      convexHull ℝ ((fun i ↦ Pi.single i (1 : ℝ)) '' {i | (∑ j, p j) - p i < q}) := by
  have hveto : vetoPlayers (weightedVotingGame q p) = {i | (∑ j, p j) - p i < q} := by
    ext i
    exact mem_vetoPlayers_weightedVotingGame_iff q hp i
  rw [core_eq_convexHull_vetoPlayers (weightedVotingGame_eq_zero_or_eq_one q p)
    (by simpa using hq), hveto]

/-! Positive attainable quotas with nonnegative weights give simple games. -/

example (q : ℝ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : 0 < q)
    (hqu : q ≤ ∑ i, p i) :
    Monotone (weightedVotingGame q p) ∧ weightedVotingGame q p ∅ = 0 ∧
      (∀ S, weightedVotingGame q p S = 0 ∨ weightedVotingGame q p S = 1) ∧
      weightedVotingGame q p univ = 1 := by
  exact ⟨monotone_weightedVotingGame q hp, by simpa using hq,
    weightedVotingGame_eq_zero_or_eq_one q p, by simpa using hqu⟩

/-! Quota three with weights two, one, one gives a unique veto player. Equal unit weights
give the three-player majority game, which has an empty core. -/

example : core (weightedVotingGame 3 (fun i : Fin 3 ↦ if i = 0 then 2 else 1)) =
    {Pi.single 0 1} := by
  have hsum : (∑ i : Fin 3, if i = 0 then (2 : ℝ) else 1) = 4 := by
    norm_num [Fin.sum_univ_succ]
  rw [core_weightedVotingGame_eq_convexHull 3 (by intro i; split_ifs <;> norm_num)
    (by rw [hsum]; norm_num)]
  have hset : {i : Fin 3 | (∑ j : Fin 3, if j = 0 then (2 : ℝ) else 1) -
      (if i = 0 then 2 else 1) < 3} = {0} := by
    ext i
    simp only [hsum, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    split_ifs <;> norm_num <;> assumption
  rw [hset, Set.image_singleton, convexHull_singleton]

example : core (weightedVotingGame 2 (fun _ : Fin 3 ↦ 1)) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,
    core_weightedVotingGame_nonempty_iff 2 (by simp) (by norm_num)]
  norm_num

/-! A zero quota makes even the empty coalition win, including when there are no players.
Such a worth function has an empty core. -/

example : core (weightedVotingGame 0 (fun _ : Fin 0 ↦ 0)) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty,
    core_weightedVotingGame_nonempty_iff 0 (by simp) (by simp)]
  simp

end TauCeti
