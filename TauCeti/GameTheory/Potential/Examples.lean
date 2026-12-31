/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.GameTheory.Potential
public import TauCeti.GameTheory.PureNash.TwoPlayerExamples
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Data.Fin.VecNotation
import TauCeti.GameTheory.Potential.ClosedPath

/-!
# Examples of potential games

Cost games that separate the notions of `TauCeti.GameTheory.Potential` from one another, and
games that show why its theorems ask for finitely many profiles.

## Main definitions

* `TauCeti.prisonersDilemmaCost`: the costs of the prisoner's dilemma.
* `TauCeti.prisonersDilemmaPotential`: an exact potential of the prisoner's dilemma.
* `TauCeti.ordinalNotExactCost`, `TauCeti.generalizedNotOrdinalCost`: the costs of two games of two
  players with two strategies each, which separate the three notions of potential.

## Main statements

* `TauCeti.isPureNashEquilibrium_prisonersDilemmaCost_iff`,
  `TauCeti.isMinOn_prisonersDilemmaPotential_iff`: in the prisoner's dilemma, mutual defection is
  the only pure Nash equilibrium and the only minimizer of the potential.
* `TauCeti.transGen_isImprovementStep_neg_matchingPenniesPayoff`: in matching pennies,
  improvement steps lead from every profile to every profile. Hence the game does not have the
  finite improvement property (`TauCeti.not_hasFiniteImprovementProperty_neg_matchingPenniesPayoff`)
  and has no generalized ordinal potential
  (`TauCeti.not_isGeneralizedOrdinalPotential_neg_matchingPenniesPayoff`).
* `TauCeti.isOrdinalPotential_ordinalNotExactCost`,
  `TauCeti.not_exists_isExactPotential_ordinalNotExactCost`: the first of these games has an
  ordinal potential but no exact potential.
* `TauCeti.isGeneralizedOrdinalPotential_generalizedNotOrdinalCost`,
  `TauCeti.not_exists_isOrdinalPotential_generalizedNotOrdinalCost`: the second one has a
  generalized ordinal potential but no real-valued ordinal potential.
* `TauCeti.exists_isExactPotential_and_not_exists_isPureNashEquilibrium_fin_one`,
  `TauCeti.exists_isExactPotential_and_not_exists_isPureNashEquilibrium_bool`: a game with an
  exact potential need not have a pure Nash equilibrium if a strategy set is infinite, or if there
  are infinitely many players with two strategies each. By
  `TauCeti.HasFiniteImprovementProperty.exists_isPureNashEquilibrium`, a game with at least one
  profile but no pure Nash equilibrium does not have the finite improvement property either.

## References

* D. Monderer and L. S. Shapley, *Potential games*, Games Econ. Behav. 14 (1996), 124–143, for
  the notions. The paper was not consulted.
* B. Peleg, *Equilibrium points for games with infinitely many players*, J. London Math. Soc. 44
  (1969), 292–294, for a game with countably many players, two strategies each and no
  equilibrium, on which the last example is modelled. It was consulted only as recalled in
  S. Rachmilevitch, *Symmetry, equilibria, and approximate equilibria in games with countably many
  players* (draft, 2013).
-/

public section

open Filter Function Relation

namespace TauCeti

section PrisonersDilemma

/-- The costs of the prisoner's dilemma, in which strategy `0` is to cooperate and strategy `1` is
to defect. The strategy of player `i` selects the row and that of the other player the column: a
player pays `1` if both cooperate and `2` if both defect, and if only one player defects, it pays
`0` and the other one pays `3`. -/
def prisonersDilemmaCost (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  !![1, 3; 0, 2] (a i) (a (1 - i))

@[simp] theorem prisonersDilemmaCost_apply (i : Fin 2) (a : Fin 2 → Fin 2) :
    prisonersDilemmaCost i a = !![1, 3; 0, 2] (a i) (a (1 - i)) := (rfl)

/-- The potential of the prisoner's dilemma: `0` if both players cooperate, `-1` if exactly one of
them defects and `-2` if both defect. -/
def prisonersDilemmaPotential (a : Fin 2 → Fin 2) : ℝ :=
  !![0, -1; -1, -2] (a 0) (a 1)

@[simp] theorem prisonersDilemmaPotential_apply (a : Fin 2 → Fin 2) :
    prisonersDilemmaPotential a = !![0, -1; -1, -2] (a 0) (a 1) := (rfl)

/-- `prisonersDilemmaPotential` is an exact potential of the prisoner's dilemma: whatever the other
player does, a player who turns from cooperation to defection saves `1`. -/
theorem isExactPotential_prisonersDilemmaPotential :
    IsExactPotential prisonersDilemmaCost prisonersDilemmaPotential := by
  rw [isExactPotential_iff]
  norm_num [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.forall_fin_two]

/-- Mutual defection is the only pure Nash equilibrium of the prisoner's dilemma. -/
theorem isPureNashEquilibrium_prisonersDilemmaCost_iff {a : Fin 2 → Fin 2} :
    IsPureNashEquilibrium (fun _ ↦ Set.univ)
      (fun i x ↦ OrderDual.toDual (prisonersDilemmaCost i x)) a ↔ ∀ i, a i = 1 := by
  rw [isExactPotential_prisonersDilemmaPotential.isPureNashEquilibrium_iff]
  revert a
  norm_num [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.forall_fin_two]

/-- Mutual defection is the only minimizer of the potential of the prisoner's dilemma. -/
theorem isMinOn_prisonersDilemmaPotential_iff {a : Fin 2 → Fin 2} :
    IsMinOn prisonersDilemmaPotential Set.univ a ↔ ∀ i, a i = 1 := by
  rw [isMinOn_univ_iff]
  revert a
  norm_num [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.forall_fin_two]

end PrisonersDilemma

section MatchingPennies

/-! In matching pennies with the costs `-matchingPenniesPayoff`, the loser pays one unit to the
winner. -/

variable {α : Type*} [DecidableEq α] [Nontrivial α]

/-- In matching pennies with at least two strategies, improvement steps lead from every profile to
every profile: player one leaves a match, and player zero restores one. In particular, every
profile lies on a cycle of improvement steps. -/
theorem transGen_isImprovementStep_neg_matchingPenniesPayoff (a a' : Fin 2 → α) :
    TransGen (IsImprovementStep (-matchingPenniesPayoff)) a a' := by
  set r := IsImprovementStep (-matchingPenniesPayoff (α := α))
  have hleave {x y : α} (h : x ≠ y) : r ![x, x] ![x, y] :=
    isImprovementStep_iff.2 ⟨1, y, by simp, by norm_num [h]⟩
  have hrestore {x y : α} (h : x ≠ y) : r ![x, y] ![y, y] :=
    isImprovementStep_iff.2 ⟨0, y, by simp, by norm_num [h]⟩
  have hne {x y : α} (h : x ≠ y) : TransGen r ![x, x] ![y, y] :=
    .head (hleave h) (.single (hrestore h))
  -- A match leads back to itself through a match on another strategy.
  have hmatch (x y : α) : TransGen r ![x, x] ![y, y] := by
    rcases eq_or_ne x y with rfl | h
    · obtain ⟨z, hz⟩ := exists_ne x
      exact (hne hz.symm).trans (hne hz)
    · exact hne h
  obtain ⟨x, y, rfl⟩ : ∃ x y, a = ![x, y] := ⟨_, _, (FinVec.etaExpand_eq a).symm⟩
  obtain ⟨z, w, rfl⟩ : ∃ z w, a' = ![z, w] := ⟨_, _, (FinVec.etaExpand_eq a').symm⟩
  have hstart : ReflTransGen r ![x, y] ![y, y] := by
    rcases eq_or_ne x y with rfl | h
    exacts [.refl, .single (hrestore h)]
  have hend : ReflTransGen r ![z, z] ![z, w] := by
    rcases eq_or_ne z w with rfl | h
    exacts [.refl, .single (hleave h)]
  exact (TransGen.trans_right hstart (hmatch y z)).trans_left hend

/-- Matching pennies with at least two strategies does not have the finite improvement
property. -/
theorem not_hasFiniteImprovementProperty_neg_matchingPenniesPayoff :
    ¬ HasFiniteImprovementProperty (-matchingPenniesPayoff : Fin 2 → (Fin 2 → α) → ℝ) := by
  intro h
  obtain ⟨a⟩ : Nonempty (Fin 2 → α) := inferInstance
  exact (hasFiniteImprovementProperty_iff_wellFounded.1 h).transGen.irrefl.irrefl a
    (transGen_swap.2 (transGen_isImprovementStep_neg_matchingPenniesPayoff a a))

/-- Matching pennies with at least two strategies has no generalized ordinal potential, with
values in any preorder. -/
theorem not_isGeneralizedOrdinalPotential_neg_matchingPenniesPayoff {T : Type*} [Preorder T]
    (Φ : (Fin 2 → α) → T) :
    ¬ IsGeneralizedOrdinalPotential (-matchingPenniesPayoff) Φ := by
  intro h
  obtain ⟨a⟩ : Nonempty (Fin 2 → α) := inferInstance
  have hlt := (transGen_isImprovementStep_neg_matchingPenniesPayoff a a).lift (p := (· > ·)) Φ
    fun _ _ ↦ h.lt_of_isImprovementStep
  rw [transGen_eq_self] at hlt
  exact lt_irrefl _ hlt

end MatchingPennies

section Separation

/-! Two games of two players with two strategies each, in which player zero is indifferent between
all profiles. They separate exact, ordinal and generalized ordinal potentials. -/

/-- The costs of a game that has an ordinal potential but no exact potential. Player zero always
pays `0`. Player one pays `0` for its first strategy and, for its second strategy, `1` or `2`
according to the strategy of player zero. -/
def ordinalNotExactCost (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  ![0, !![0, 1; 0, 2] (a 0) (a 1)] i

@[simp] theorem ordinalNotExactCost_apply (i : Fin 2) (a : Fin 2 → Fin 2) :
    ordinalNotExactCost i a = ![0, !![0, 1; 0, 2] (a 0) (a 1)] i := (rfl)

/-- The function that is `0` where player one plays its first strategy and `1` elsewhere is an
ordinal potential of `ordinalNotExactCost`. -/
theorem isOrdinalPotential_ordinalNotExactCost :
    IsOrdinalPotential ordinalNotExactCost (fun a ↦ (![0, 1] (a 1) : ℝ)) := by
  rw [isOrdinalPotential_iff]
  norm_num [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.forall_fin_two]

/-- **An ordinal potential need not be exact**: `ordinalNotExactCost` has no exact potential,
although it has an ordinal potential by `isOrdinalPotential_ordinalNotExactCost`. -/
theorem not_exists_isExactPotential_ordinalNotExactCost :
    ¬ ∃ Φ, IsExactPotential ordinalNotExactCost Φ := by
  rw [exists_isExactPotential_iff_fourCycle]
  intro h
  -- The cost changes along this four-cycle are `0`, `2`, `0` and `-1`.
  have hcycle := h ![0, 0] 0 1 (by decide) 1 1
  norm_num at hcycle

/-- The costs of a game that has a generalized ordinal potential but no real-valued ordinal
potential. Player zero always pays `0`. Player one pays `1` if both players choose their second
strategy and `0` otherwise. -/
def generalizedNotOrdinalCost (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  ![0, !![0, 0; 0, 1] (a 0) (a 1)] i

@[simp] theorem generalizedNotOrdinalCost_apply (i : Fin 2) (a : Fin 2 → Fin 2) :
    generalizedNotOrdinalCost i a = ![0, !![0, 0; 0, 1] (a 0) (a 1)] i := (rfl)

/-- The cost of player one is a generalized ordinal potential of `generalizedNotOrdinalCost`. -/
theorem isGeneralizedOrdinalPotential_generalizedNotOrdinalCost :
    IsGeneralizedOrdinalPotential generalizedNotOrdinalCost (generalizedNotOrdinalCost 1) := by
  rw [isGeneralizedOrdinalPotential_iff]
  norm_num [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.forall_fin_two]

/-- **A generalized ordinal potential need not be ordinal**: `generalizedNotOrdinalCost` has no
real-valued ordinal potential, although it has a real-valued generalized ordinal potential by
`isGeneralizedOrdinalPotential_generalizedNotOrdinalCost`. -/
theorem not_exists_isOrdinalPotential_generalizedNotOrdinalCost :
    ¬ ∃ Φ : (Fin 2 → Fin 2) → ℝ, IsOrdinalPotential generalizedNotOrdinalCost Φ := by
  rintro ⟨Φ, h⟩
  -- Player one lowers its cost by the deviation from `![1, 1]` to `![1, 0]`. Three deviations
  -- that leave the cost of the deviating player unchanged also lead from `![1, 1]` to `![1, 0]`.
  have hlt := h.lt_iff ![1, 1] 1 0
  have h₁ := h.lt_iff ![1, 1] 0 0
  have h₂ := h.lt_iff ![0, 1] 1 0
  have h₃ := h.lt_iff ![0, 0] 0 1
  norm_num at hlt h₁ h₂ h₃
  exact (hlt.trans_le (h₁.trans (h₂.trans h₃))).false

end Separation

section Infinite

/-- **A game with an exact potential need not have a pure Nash equilibrium if a strategy set is
infinite.** In the game of the proof, the only player pays `-n` for the strategy `n : ℕ`. -/
theorem exists_isExactPotential_and_not_exists_isPureNashEquilibrium_fin_one :
    ∃ C : Fin 1 → (Fin 1 → ℕ) → ℝ, (∃ Φ, IsExactPotential C Φ) ∧
      ¬ ∃ a, IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a := by
  refine ⟨fun _ a ↦ -(a 0 : ℝ), ⟨fun a ↦ -(a 0 : ℝ), isExactPotential_iff.2 fun _ _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨a, ha⟩
  have hle := ha.deviation_le (i := 0) (t := a 0 + 1) trivial
  rw [OrderDual.toDual_le_toDual] at hle
  norm_num at hle

/-- **A game with an exact potential need not have a pure Nash equilibrium if there are infinitely
many players**, even if each of them has only two strategies. In the game of the proof, player
`i : ℕ` pays `(1 / 2) ^ i` unless it chooses `true` exactly when all but finitely many players
choose `false`. -/
theorem exists_isExactPotential_and_not_exists_isPureNashEquilibrium_bool :
    ∃ C : ℕ → (ℕ → Bool) → ℝ, (∃ Φ, IsExactPotential C Φ) ∧
      ¬ ∃ a, IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a := by
  classical
  -- No single deviation changes whether all but finitely many players choose `false`.
  let F (a : ℕ → Bool) : Prop := ∀ᶠ j in cofinite, a j = false
  have hF (a : ℕ → Bool) (i : ℕ) (b : Bool) : F (update a i b) ↔ F a :=
    eventually_congr ((update_eventuallyEq_cofinite a i b).mono fun j hj ↦ by rw [hj])
  let C (i : ℕ) (a : ℕ → Bool) : ℝ := if a i = true ↔ F a then 0 else (1 / 2) ^ i
  have hsum (a : ℕ → Bool) : Summable fun i ↦ C i a :=
    summable_geometric_two.summable_of_eq_zero_or_self fun i ↦ ite_eq_or_eq _ _ _
  refine ⟨C, ⟨fun a ↦ ∑' i, C i a, isExactPotential_iff.2 fun a i b ↦ ?_⟩, ?_⟩
  · -- The deviation of player `i` changes the cost of no other player, so the total cost changes
    -- by as much as the cost of player `i`.
    have hupd : (fun j ↦ C j (update a i b)) = update (fun j ↦ C j a) i (C i (update a i b)) :=
      eq_update_iff.2 ⟨rfl, fun j hj ↦ by simp [C, hF, hj]⟩
    rw [hupd, ((hsum a).hasSum.update i _).tsum_eq, add_sub_cancel_right]
  · rintro ⟨a, ha⟩
    -- No player pays at an equilibrium. So all players make the same choice, but then they all pay.
    have h (i : ℕ) : a i = true ↔ F a := by
      have hle : C i a ≤ C i (update a i (decide (F a))) :=
        OrderDual.toDual_le_toDual.1 (ha.deviation_le trivial)
      have hzero : C i (update a i (decide (F a))) = 0 := by simp [C, hF]
      by_contra hi
      have hpos : 0 < C i a := by simp [C, hi]
      exact (hle.trans_eq hzero).not_gt hpos
    by_cases ha' : F a
    · obtain ⟨j, hj⟩ := ha'.exists
      simp [(h j).2 ha'] at hj
    · exact ha' (.of_forall fun j ↦ by simpa [ha'] using h j)

end Infinite

end TauCeti
