/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.MatrixGame
public import TauCeti.GameTheory.SequenceForm
import TauCeti.Analysis.Convex.Combination
import TauCeti.GameTheory.MatrixGame.SelfPlay
import Mathlib.Tactic.Ring

/-!
# Two-player zero-sum games in sequence form

A two-player zero-sum sequential game is given in sequence form by a decision process for each
player, with parent maps `parent₁` and `parent₂`, and a payoff matrix `G` indexed by the sequences
of the two players. When the players' strategies have sequence forms `x` and `y`, the second player
pays the first the expected amount `Matrix.payoff G x y = x ⬝ᵥ (G *ᵥ y)`. So the game is a matrix
game in which the players choose from the sequence-form polytopes instead of the simplices.

The polytopes of forests are compact and convex, so the maximin and minimax payoffs of such a game
agree, and when every decision point has an action, there is a pair of strategies that are best
responses to each other. If two players repeat the game with small regret against
the points of their polytopes, the averages of their sequence forms are nearly such a pair. These
are averages of sequence forms, not of behavioral strategies.

## Main results

* `TauCeti.exists_payoff_le_and_le_payoff_sequenceFormPolytope`: a pair of strategies that are best
  responses to each other, when every decision point has an action.
* `TauCeti.iSup_iInf_payoff_sequenceFormPolytope_eq`: the minimax equality over the two polytopes.
* `TauCeti.payoff_sub_payoff_le_of_sequenceForm_regret_le`: if the regrets after `T` rounds are at
  most `R₁` and `R₂`, the duality gap of the averages is at most `(R₁ + R₂) / T`.
* `TauCeti.abs_payoff_sub_iSup_iInf_sequenceFormPolytope_le_of_regret_le`: the payoff of the
  averages is then within `(R₁ + R₂) / T` of the maximin value, if the second decision process is a
  forest. When both are, this is the common value of the minimax equality.

## References

* D. Koller, N. Megiddo and B. von Stengel, *Fast algorithms for finding randomized strategies
  in game trees*, STOC 1994, 750–759.
* M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
  incomplete information*, NeurIPS 2007, Theorem 2.
* G. Farina, C. Kroer and T. Sandholm, *Online convex optimization for sequential decision
  processes and extensive-form games*, AAAI 2019, arXiv:1809.03075, Theorem 3.
-/

public section

open Finset Matrix

namespace TauCeti

variable {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂] {A₁ : J₁ → Type*} {A₂ : J₂ → Type*}
  [∀ j, Fintype (A₁ j)] [∀ j, Fintype (A₂ j)] {parent₁ : J₁ → Option (Σ j, A₁ j)}
  {parent₂ : J₂ → Option (Σ j, A₂ j)} {ρ₁ : J₁ → ℕ} {ρ₂ : J₂ → ℕ}

/-- **Equilibria of zero-sum games in sequence form**: if both decision processes are forests in
which every decision point has an action, there are strategies `a` and `b` of the two players that
are best responses to each other, the first player maximizing the payoff and the second minimizing
it. -/
theorem exists_payoff_le_and_le_payoff_sequenceFormPolytope [∀ j, Nonempty (A₁ j)]
    [∀ j, Nonempty (A₂ j)] (hρ₁ : ∀ j j' a, parent₁ j = some ⟨j', a⟩ → ρ₁ j' < ρ₁ j)
    (hρ₂ : ∀ j j' a, parent₂ j = some ⟨j', a⟩ → ρ₂ j' < ρ₂ j)
    (G : Matrix (Option (Σ j, A₁ j)) (Option (Σ j, A₂ j)) ℝ) :
    ∃ a ∈ sequenceFormPolytope parent₁, ∃ b ∈ sequenceFormPolytope parent₂,
      (∀ x ∈ sequenceFormPolytope parent₁, G.payoff x b ≤ G.payoff a b) ∧
        ∀ y ∈ sequenceFormPolytope parent₂, G.payoff a b ≤ G.payoff a y :=
  G.exists_payoff_le_and_le_payoff (sequenceFormPolytope_nonempty hρ₁)
    (convex_sequenceFormPolytope parent₁) (isCompact_sequenceFormPolytope hρ₁)
    (sequenceFormPolytope_nonempty hρ₂) (convex_sequenceFormPolytope parent₂)
    (isCompact_sequenceFormPolytope hρ₂)

/-- **The minimax equality for zero-sum games in sequence form**: if both decision processes are
forests, the maximin and minimax payoffs over the sequence-form polytopes agree. Their common value
is the value of the game. -/
theorem iSup_iInf_payoff_sequenceFormPolytope_eq
    (hρ₁ : ∀ j j' a, parent₁ j = some ⟨j', a⟩ → ρ₁ j' < ρ₁ j)
    (hρ₂ : ∀ j j' a, parent₂ j = some ⟨j', a⟩ → ρ₂ j' < ρ₂ j)
    (G : Matrix (Option (Σ j, A₁ j)) (Option (Σ j, A₂ j)) ℝ) :
    ⨆ x : sequenceFormPolytope parent₁, ⨅ y : sequenceFormPolytope parent₂, G.payoff x y =
      ⨅ y : sequenceFormPolytope parent₂, ⨆ x : sequenceFormPolytope parent₁, G.payoff x y :=
  G.iSup_iInf_payoff_eq_iInf_iSup_of_isCompact (convex_sequenceFormPolytope parent₁)
    (isCompact_sequenceFormPolytope hρ₁) (convex_sequenceFormPolytope parent₂)
    (isCompact_sequenceFormPolytope hρ₂)

variable {G : Matrix (Option (Σ j, A₁ j)) (Option (Σ j, A₂ j)) ℝ}
  {x : ℕ → Option (Σ j, A₁ j) → ℝ} {y : ℕ → Option (Σ j, A₂ j) → ℝ} {T : ℕ} {R₁ R₂ : ℝ}

/-- **The duality gap of no-regret play in sequence form.** Let the first player play `x t` with
regret at most `R₁` against the utility vectors `G *ᵥ y t`, and the second player play `y t` with
regret at most `R₂` against the utility vectors `-(x t ᵥ* G)`, over `T` rounds, both regrets being
measured against every point of the player's sequence-form polytope. Then the averages `xbar` and
`ybar` satisfy `payoff G x' ybar - payoff G xbar y' ≤ (R₁ + R₂) / T` for all points `x'` and `y'` of
the polytopes. For `T ≥ 1` and plays in the polytopes, the averages lie in the polytopes by
`Convex.inv_smul_sum_range_mem`. -/
theorem payoff_sub_payoff_le_of_sequenceForm_regret_le
    (hx : ∀ x' ∈ sequenceFormPolytope parent₁,
      ∑ t ∈ range T, ∑ s, (G *ᵥ y t) s * (x' s - x t s) ≤ R₁)
    (hy : ∀ y' ∈ sequenceFormPolytope parent₂,
      ∑ t ∈ range T, ∑ s, (-(x t ᵥ* G)) s * (y' s - y t s) ≤ R₂)
    {x' : Option (Σ j, A₁ j) → ℝ} (hx' : x' ∈ sequenceFormPolytope parent₁)
    {y' : Option (Σ j, A₂ j) → ℝ} (hy' : y' ∈ sequenceFormPolytope parent₂) :
    G.payoff x' ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) -
        G.payoff ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) y' ≤ (R₁ + R₂) / T := by
  refine G.payoff_sub_payoff_le_of_sum_sub_le ((hx x' hx').trans_eq' ?_)
    ((hy y' hy').trans_eq' ?_) <;>
  · refine sum_congr rfl fun t _ ↦ ?_
    simp only [dotProduct, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by ring

/-- **No-regret play in sequence form approximates the maximin value.** In the situation of
`TauCeti.payoff_sub_payoff_le_of_sequenceForm_regret_le`, if the second player's decision process is
a forest, `T ≥ 1` and the plays lie in the sequence-form polytopes, the payoff of the averages is
within `(R₁ + R₂) / T` of the maximin value. If the first player's decision process is a forest too,
this is the value of the game, by `TauCeti.iSup_iInf_payoff_sequenceFormPolytope_eq`. -/
theorem abs_payoff_sub_iSup_iInf_sequenceFormPolytope_le_of_regret_le
    (hρ₂ : ∀ j j' a, parent₂ j = some ⟨j', a⟩ → ρ₂ j' < ρ₂ j) (hT : T ≠ 0)
    (hxs : ∀ t < T, x t ∈ sequenceFormPolytope parent₁)
    (hys : ∀ t < T, y t ∈ sequenceFormPolytope parent₂)
    (hx : ∀ x' ∈ sequenceFormPolytope parent₁,
      ∑ t ∈ range T, ∑ s, (G *ᵥ y t) s * (x' s - x t s) ≤ R₁)
    (hy : ∀ y' ∈ sequenceFormPolytope parent₂,
      ∑ t ∈ range T, ∑ s, (-(x t ᵥ* G)) s * (y' s - y t s) ≤ R₂) :
    |G.payoff ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) -
        ⨆ x : sequenceFormPolytope parent₁, ⨅ y : sequenceFormPolytope parent₂, G.payoff x y| ≤
      (R₁ + R₂) / T :=
  G.abs_payoff_sub_iSup_iInf_le_of_isBounded (isCompact_sequenceFormPolytope hρ₂).isBounded
    ((convex_sequenceFormPolytope parent₁).inv_smul_sum_range_mem hT hxs)
    ((convex_sequenceFormPolytope parent₂).inv_smul_sum_range_mem hT hys) fun _ hx' _ hy' ↦
      payoff_sub_payoff_le_of_sequenceForm_regret_le hx hy hx' hy'

end TauCeti
