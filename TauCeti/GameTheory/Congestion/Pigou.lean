/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Congestion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Pigou's network with two players

In the congestion game `TauCeti.CongestionGame.pigou`, each of two players takes one of two links.
The first costs each user `2`, and the second costs each user the number of its users.

This game shows two things about the pure Nash equilibria that Rosenthal's theorem provides.
They need not have the same social cost, which is the sum of the players' costs: here it is `3`
at two equilibria and `4` at the third. And Rosenthal's potential is not the social cost: it takes
the value `3` at all three equilibria, and the social cost is not even an ordinal potential.

## Main definitions

* `TauCeti.CongestionGame.pigou`: Pigou's network with two players.

## Main statements

* `TauCeti.CongestionGame.playerCost_pigou`, `TauCeti.CongestionGame.sum_playerCost_pigou` and
  `TauCeti.CongestionGame.rosenthalPotential_pigou`: the players' costs, the social cost and
  Rosenthal's potential at each profile.
* `TauCeti.CongestionGame.isPureNashEquilibrium_pigou_iff`: a profile is a pure Nash equilibrium
  unless both players take the first link.
* `TauCeti.CongestionGame.image_sum_playerCost_isPureNashEquilibrium_pigou`: the social costs of
  the pure Nash equilibria are `3` and `4`.
* `TauCeti.CongestionGame.not_isOrdinalPotential_sum_playerCost_pigou`: the social cost is not an
  ordinal potential.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes, Stanford University, 2013,
  Lecture 12, Section 2 and Figure 4, for the network and its equilibria.
-/

public section

namespace TauCeti.CongestionGame

open Finset

/-- Pigou's network with two players: each player takes one of two links, of which the first
costs each user `2` and the second costs each user the number of its users. -/
def pigou : CongestionGame (Fin 2) (Fin 2) (fun _ ↦ Fin 2) ℝ where
  uses _ b := {b}
  resourceCost e k := if e = 0 then 2 else k

/-- Each strategy in Pigou's network uses just the corresponding link. -/
@[simp]
theorem pigou_uses (i b : Fin 2) : pigou.uses i b = {b} := (rfl)

/-- The first link costs `2` and the second costs its load. -/
@[simp]
theorem pigou_resourceCost (e : Fin 2) (k : ℕ) :
    pigou.resourceCost e k = if e = 0 then 2 else (k : ℝ) := (rfl)

/-- The load of a link in Pigou's network is the number of players who take it. -/
@[simp]
theorem load_pigou (a : Fin 2 → Fin 2) (e : Fin 2) : pigou.load a e = #{i | a i = e} := by
  simp [load_def, eq_comm]

/-- A player in Pigou's network pays `1` if it is alone on the second link, and `2` otherwise. -/
@[simp]
theorem playerCost_pigou (i : Fin 2) (a : Fin 2 → Fin 2) :
    pigou.playerCost i a = if a i = 1 ∧ a 0 ≠ a 1 then 1 else 2 := by
  simp only [playerCost_def, pigou_uses, sum_singleton, pigou_resourceCost, load_pigou,
    card_filter, Fin.sum_univ_two]
  obtain h₀ | h₀ : a 0 = 0 ∨ a 0 = 1 := by omega
  all_goals obtain h₁ | h₁ : a 1 = 0 ∨ a 1 = 1 := by omega
  all_goals fin_cases i <;> norm_num [h₀, h₁]

/-- The social cost in Pigou's network is `4` if both players take the same link, and `3`
otherwise. -/
@[simp↓]
theorem sum_playerCost_pigou (a : Fin 2 → Fin 2) :
    ∑ i, pigou.playerCost i a = if a 0 = a 1 then 4 else 3 := by
  simp only [playerCost_pigou, Fin.sum_univ_two]
  grind

/-- Rosenthal's potential in Pigou's network is `4` if both players take the first link, and `3`
otherwise. -/
@[simp]
theorem rosenthalPotential_pigou (a : Fin 2 → Fin 2) :
    pigou.rosenthalPotential a = if a = ![0, 0] then 4 else 3 := by
  simp only [rosenthalPotential_def, pigou_resourceCost, load_pigou, card_filter,
    Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]
  obtain h₀ | h₀ : a 0 = 0 ∨ a 0 = 1 := by omega
  all_goals obtain h₁ | h₁ : a 1 = 0 ∨ a 1 = 1 := by omega
  all_goals norm_num [h₀, h₁, sum_Icc_succ_top]

/-- A profile in Pigou's network is a pure Nash equilibrium exactly when the players do not both
take the first link. -/
@[simp↓]
theorem isPureNashEquilibrium_pigou_iff (a : Fin 2 → Fin 2) :
    IsPureNashEquilibrium (fun _ ↦ Set.univ)
      (fun i x ↦ OrderDual.toDual (pigou.playerCost i x)) a ↔ a ≠ ![0, 0] := by
  rw [pigou.isExactPotential_rosenthalPotential.isPureNashEquilibrium_iff]
  refine ⟨?_, fun h i b ↦ ?_⟩
  · rintro h rfl
    have := h 0 1
    norm_num at this
  · rw [rosenthalPotential_pigou, rosenthalPotential_pigou, ite_eq_right h]
    split_ifs <;> norm_num

/-- The social costs of the pure Nash equilibria of Pigou's network are exactly `3` and `4`. So
the pure Nash equilibria of a congestion game can have different social costs. -/
theorem image_sum_playerCost_isPureNashEquilibrium_pigou :
    (fun a ↦ ∑ i, pigou.playerCost i a) ''
      {a | IsPureNashEquilibrium (fun _ ↦ Set.univ)
        (fun i x ↦ OrderDual.toDual (pigou.playerCost i x)) a} = {3, 4} := by
  simp only [isPureNashEquilibrium_pigou_iff, sum_playerCost_pigou]
  refine Set.Subset.antisymm ?_ (Set.pair_subset ⟨![0, 1], ?_⟩ ⟨![1, 1], ?_⟩)
  · rintro _ ⟨a, -, rfl⟩
    dsimp only
    split_ifs <;> simp
  all_goals simp

/-- The social cost in Pigou's network is not an ordinal potential: when both players take the
second link, a player who moves to the first lowers the social cost but not its own cost. -/
theorem not_isOrdinalPotential_sum_playerCost_pigou :
    ¬ IsOrdinalPotential pigou.playerCost fun a ↦ ∑ i, pigou.playerCost i a := by
  intro h
  have := h.lt_iff ![1, 1] 0 0
  norm_num [sum_playerCost_pigou] at this

end TauCeti.CongestionGame
