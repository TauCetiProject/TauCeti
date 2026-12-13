/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.MinimumCut.Noncrossing
public import TauCeti.Combinatorics.Network.CutSubmodular
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A directed counterexample to minimum-cut uncrossing

The non-crossing lemma for minimum cuts requires a symmetric cut function. This file gives a
four-vertex directed counterexample showing why that hypothesis is necessary. The nonzero
capacities are

* `0 → 1 : 1` and `0 → 3 : 3`;
* `2 → 0 : 2` and `2 → 3 : 2`;
* `3 → 0 : 2` and `3 → 1 : 2`.

The side `{0, 3}` is a minimum `0`–`1` cut. However, the unique minimum `0`–`3` side is
`{0, 1}`, while the unique minimum `3`–`0` side is `{1, 3}`. Neither lies in `{0, 3}`, so the
contained-side conclusion of `TauCeti.TerminalCut.IsMinimum.exists_isMinimum_subset` fails without
symmetry.
-/

public section

namespace TauCeti.Examples.DirectedNoncrossing

open Finset TerminalCut

/-- The directed capacity assignment for the non-crossing counterexample. -/
def capacity : Assignment (fun _ _ : Fin 4 ↦ Unit) ℕ :=
  fun x y _ ↦ ![![0, 1, 0, 3], ![0, 0, 0, 0], ![2, 0, 0, 2], ![2, 2, 0, 0]] x y

/-- Evaluation of the directed capacity assignment on an arrow. -/
@[simp]
theorem capacity_apply (x y : Fin 4) (e : Unit) :
    capacity (x := x) (y := y) e =
      if x = 0 ∧ y = 1 then 1
      else if x = 0 ∧ y = 3 then 3
      else if x = 2 ∧ y = 0 then 2
      else if x = 2 ∧ y = 3 then 2
      else if x = 3 ∧ y = 0 then 2
      else if x = 3 ∧ y = 1 then 2
      else 0 := by
  fin_cases x <;> fin_cases y <;> simp [capacity]

/-- The outgoing directed cut capacity in the non-crossing counterexample. -/
def cut (S : Finset (Fin 4)) : ℕ := arrowSum capacity S Sᶜ

/-- The directed cut capacity is the sum of capacities of arrows leaving the side. -/
theorem cut_def (S : Finset (Fin 4)) : cut S = arrowSum capacity S Sᶜ :=
  (rfl)

/-- The directed cut function in the counterexample is submodular. -/
theorem isSubmodular_cut : IsSubmodular cut :=
  isSubmodular_outgoingArrowSum capacity fun _ _ _ ↦ Nat.zero_le _

private theorem admissible_zero_one {S : Finset (Fin 4)}
    (hS : IsAdmissible {0} {1} S) :
    S = {0} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {0, 2, 3} := by
  obtain ⟨h0, h1⟩ := isAdmissible_singleton.mp hS
  by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext v; fin_cases v <;> simp_all)))
  · exact Or.inr (Or.inl (by ext v; fin_cases v <;> simp_all))
  · exact Or.inr (Or.inr (Or.inl (by ext v; fin_cases v <;> simp_all)))
  · exact Or.inl (by ext v; fin_cases v <;> simp_all)

private theorem admissible_zero_three {S : Finset (Fin 4)}
    (hS : IsAdmissible {0} {3} S) :
    S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2} := by
  obtain ⟨h0, h3⟩ := isAdmissible_singleton.mp hS
  by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext v; fin_cases v <;> simp_all)))
  · exact Or.inr (Or.inl (by ext v; fin_cases v <;> simp_all))
  · exact Or.inr (Or.inr (Or.inl (by ext v; fin_cases v <;> simp_all)))
  · exact Or.inl (by ext v; fin_cases v <;> simp_all)

private theorem admissible_three_zero {S : Finset (Fin 4)}
    (hS : IsAdmissible {3} {0} S) :
    S = {3} ∨ S = {1, 3} ∨ S = {2, 3} ∨ S = {1, 2, 3} := by
  obtain ⟨h3, h0⟩ := isAdmissible_singleton.mp hS
  by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext v; fin_cases v <;> simp_all)))
  · exact Or.inr (Or.inl (by ext v; fin_cases v <;> simp_all))
  · exact Or.inr (Or.inr (Or.inl (by ext v; fin_cases v <;> simp_all)))
  · exact Or.inl (by ext v; fin_cases v <;> simp_all)

-- `norm_num` evaluates the resulting finite sums but does not turn a `Finset` complement into
-- an explicit enumeration, so each cut computation first supplies that finite complement.
private theorem cut_zero : cut {0} = 4 := by
  rw [cut, show ({0} : Finset (Fin 4))ᶜ = {1, 2, 3} by decide]
  norm_num [capacity, arrowSum_def]

/-- The side `{0, 1}` has directed cut capacity three. -/
@[simp]
theorem cut_zero_one : cut {0, 1} = 3 := by
  rw [cut, show ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} by decide]
  norm_num [capacity, arrowSum_def]

private theorem cut_zero_two : cut {0, 2} = 6 := by
  rw [cut, show ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} by decide]
  norm_num [capacity, arrowSum_def]

/-- The side `{0, 3}` has directed cut capacity three. -/
@[simp]
theorem cut_zero_three : cut {0, 3} = 3 := by
  rw [cut, show ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} by decide]
  norm_num [capacity, arrowSum_def]

private theorem cut_zero_one_two : cut {0, 1, 2} = 5 := by
  rw [cut, show ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} by decide]
  norm_num [capacity, arrowSum_def]

private theorem cut_zero_two_three : cut {0, 2, 3} = 3 := by
  rw [cut, show ({0, 2, 3} : Finset (Fin 4))ᶜ = {1} by decide]
  norm_num [capacity, arrowSum_def]

private theorem cut_three : cut {3} = 4 := by
  rw [cut, show ({3} : Finset (Fin 4))ᶜ = {0, 1, 2} by decide]
  norm_num [capacity, arrowSum_def]

/-- The side `{1, 3}` has directed cut capacity two. -/
@[simp]
theorem cut_one_three : cut {1, 3} = 2 := by
  rw [cut, show ({1, 3} : Finset (Fin 4))ᶜ = {0, 2} by decide]
  norm_num [capacity, arrowSum_def]

private theorem cut_two_three : cut {2, 3} = 6 := by
  rw [cut, show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} by decide]
  norm_num [capacity, arrowSum_def]

private theorem cut_one_two_three : cut {1, 2, 3} = 4 := by
  rw [cut, show ({1, 2, 3} : Finset (Fin 4))ᶜ = {0} by decide]
  norm_num [capacity, arrowSum_def]

/-- The side `{0, 3}` is a minimum directed cut from `0` to `1`, of value three. -/
theorem isMinimum_zero_one : IsMinimum cut {0} {1} {0, 3} := by
  rw [isMinimum_iff]
  refine ⟨by simp, fun S hS ↦ ?_⟩
  rcases admissible_zero_one hS with rfl | rfl | rfl | rfl
  · rw [cut_zero_three, cut_zero]; omega
  · rw [cut_zero_three, cut_zero_two]; omega
  · exact le_rfl
  · rw [cut_zero_three, cut_zero_two_three]

/-- The unique minimum directed cut from `0` to `3` has side `{0, 1}` and value three. -/
@[simp]
theorem isMinimum_zero_three_iff {S : Finset (Fin 4)} :
    IsMinimum cut {0} {3} S ↔ S = {0, 1} := by
  constructor
  · intro hS
    rcases admissible_zero_three hS.admissible with rfl | h | rfl | rfl
    · have := hS.le (isAdmissible_singleton.mpr (by simp) :
        IsAdmissible {0} {3} ({0, 1} : Finset (Fin 4)))
      rw [cut_zero, cut_zero_one] at this
      omega
    · exact h
    · have := hS.le (isAdmissible_singleton.mpr (by simp) :
        IsAdmissible {0} {3} ({0, 1} : Finset (Fin 4)))
      rw [cut_zero_two, cut_zero_one] at this
      omega
    · have := hS.le (isAdmissible_singleton.mpr (by simp) :
        IsAdmissible {0} {3} ({0, 1} : Finset (Fin 4)))
      rw [cut_zero_one_two, cut_zero_one] at this
      omega
  · rintro rfl
    rw [isMinimum_iff]
    refine ⟨by simp, fun T hT ↦ ?_⟩
    rcases admissible_zero_three hT with rfl | rfl | rfl | rfl
    · rw [cut_zero_one, cut_zero]; omega
    · exact le_rfl
    · rw [cut_zero_one, cut_zero_two]; omega
    · rw [cut_zero_one, cut_zero_one_two]; omega

/-- The unique minimum directed cut from `3` to `0` has side `{1, 3}` and value two. -/
@[simp]
theorem isMinimum_three_zero_iff {S : Finset (Fin 4)} :
    IsMinimum cut {3} {0} S ↔ S = {1, 3} := by
  constructor
  · intro hS
    rcases admissible_three_zero hS.admissible with rfl | h | rfl | rfl
    · have := hS.le (isAdmissible_singleton.mpr (by simp) :
        IsAdmissible {3} {0} ({1, 3} : Finset (Fin 4)))
      rw [cut_three, cut_one_three] at this
      omega
    · exact h
    · have := hS.le (isAdmissible_singleton.mpr (by simp) :
        IsAdmissible {3} {0} ({1, 3} : Finset (Fin 4)))
      rw [cut_two_three, cut_one_three] at this
      omega
    · have := hS.le (isAdmissible_singleton.mpr (by simp) :
        IsAdmissible {3} {0} ({1, 3} : Finset (Fin 4)))
      rw [cut_one_two_three, cut_one_three] at this
      omega
  · rintro rfl
    rw [isMinimum_iff]
    refine ⟨by simp, fun T hT ↦ ?_⟩
    rcases admissible_three_zero hT with rfl | rfl | rfl | rfl
    · rw [cut_one_three, cut_three]; omega
    · exact le_rfl
    · rw [cut_one_three, cut_two_three]; omega
    · rw [cut_one_three, cut_one_two_three]; omega

/-- The contained-side conclusion of the minimum-cut non-crossing lemma fails for this directed
cut function: neither orientation of a minimum `0`–`3` cut has a side contained in `{0, 3}`. -/
theorem not_exists_isMinimum_subset :
    ¬∃ S ⊆ ({0, 3} : Finset (Fin 4)),
      IsMinimum cut {0} {3} S ∨ IsMinimum cut {3} {0} S := by
  rintro ⟨S, hS, hmin | hmin⟩
  · rw [isMinimum_zero_three_iff] at hmin
    subst S
    have h1 : (1 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := hS (by simp)
    simp at h1
  · rw [isMinimum_three_zero_iff] at hmin
    subst S
    have h1 : (1 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) := hS (by simp)
    simp at h1

/-- The directed cut function is not symmetric submodular: it is submodular, but the conclusion
of the symmetric minimum-cut non-crossing lemma fails. -/
theorem not_isSymmSubmodular_cut : ¬IsSymmSubmodular cut := by
  intro hcut
  obtain ⟨S, hS, hmin⟩ := isMinimum_zero_one.exists_isMinimum_subset hcut (u := 0) (v := 3)
    (by simp) (by simp) (by decide)
  exact not_exists_isMinimum_subset ⟨S, hS, hmin⟩

end TauCeti.Examples.DirectedNoncrossing
