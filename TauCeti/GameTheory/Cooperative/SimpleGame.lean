/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Dividend
public import TauCeti.GameTheory.Cooperative.Veto
import Mathlib.Tactic.Linarith

/-!
# Winning coalitions of simple games

In a monotone zero-one game, superadditivity rules out exactly the pairs of disjoint
winning coalitions. For unanimity games the prescribed coalition is itself winning and
its members are precisely the veto players, which determines the core.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- A monotone binary game is superadditive exactly when any two winning coalitions
intersect. Neither normalization nor finiteness of the player type is required. -/
theorem superadditive_iff_not_disjoint_of_eq_one {v : Finset ι → ℝ} (hv : Monotone v)
    (h01 : ∀ S, v S = 0 ∨ v S = 1) :
    (∀ S T, Disjoint S T → v S + v T ≤ v (S ∪ T)) ↔
      ∀ S T, v S = 1 → v T = 1 → ¬Disjoint S T := by
  constructor
  · intro h S T hS hT hd
    have hle := h S T hd
    rcases h01 (S ∪ T) with hU | hU <;> linarith
  · intro h S T hd
    rcases h01 S with hS | hS
    · rw [hS, zero_add]
      exact hv subset_union_right
    rcases h01 T with hT | hT
    · rw [hT, add_zero]
      exact hv subset_union_left
    exact (h S T hS hT hd).elim

/-- The veto players of a unanimity game are exactly the members of its defining coalition. -/
@[simp]
theorem vetoPlayers_unanimity (S : Finset ι) : vetoPlayers (unanimity S) = S := by
  ext i
  rw [mem_vetoPlayers]
  exact ⟨fun h ↦ h S (unanimity_of_subset (Subset.refl _)),
    fun hi T hT ↦ unanimity_eq_one_iff.mp hT hi⟩

/-- The core of a unanimity game is the simplex spanned by the unit payoffs to its members.
For the empty coalition both sides are empty. -/
theorem core_unanimity_eq_convexHull [Fintype ι] (S : Finset ι) :
    core (unanimity S) = convexHull ℝ ((fun i ↦ Pi.single i (1 : ℝ)) '' (S : Set ι)) := by
  rw [core_eq_convexHull_vetoPlayers (unanimity_eq_zero_or_eq_one S)
    (unanimity_of_subset (subset_univ S)), vetoPlayers_unanimity]

end TauCeti
