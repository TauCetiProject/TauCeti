/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Potential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Closed paths of deviations and exact potentials

A path of unilateral deviations from `a` is a list `s : List (Σ i, A i)`; `⟨i, b⟩` sets player
`i`'s strategy to `b`. For finitely many players and costs in an additive commutative group, a cost
game has an exact potential iff every closed path has cost change zero
(`TauCeti.exists_isExactPotential_iff_closedPath`), iff every four-cycle in which two distinct
players each deviate and return has total cost change zero
(`TauCeti.exists_isExactPotential_iff_fourCycle`); the strategy sets need not be finite. Matching
pennies over `ℤ` has no exact potential (`TauCeti.not_exists_isExactPotential_matchingPennies`).
(Monderer and Shapley 1996.)
-/

public section
namespace TauCeti
open Function
variable {N : Type*} [DecidableEq N] {A : N → Type*} {R : Type*}
/-- The profile reached from `a` by the unilateral deviations of the list `s`, in order;
a deviation `⟨i, b⟩` sets player `i`'s strategy to `b`. -/
def deviateAlong (a : ∀ i, A i) (s : List (Σ i, A i)) : ∀ i, A i :=
  s.foldl (fun x d ↦ update x d.1 d.2) a

/-- The total change in the deviators' costs along the deviations of `s` from `a`: each
deviation contributes the change in the cost of the player who deviates. -/
def pathCostChange [Zero R] [Add R] [Sub R] (C : N → (∀ i, A i) → R) :
    (∀ i, A i) → List (Σ i, A i) → R
  | _, [] => 0
  | a, d :: s =>
      (C d.1 (update a d.1 d.2) - C d.1 a) + pathCostChange C (update a d.1 d.2) s
/-- The empty path reaches its starting profile. -/
@[simp] theorem deviateAlong_nil (a : ∀ i, A i) : deviateAlong a [] = a := (rfl)
/-- The empty path has cost change zero. -/
@[simp] theorem pathCostChange_nil [Zero R] [Add R] [Sub R] (C : N → (∀ i, A i) → R)
    (a : ∀ i, A i) : pathCostChange C a [] = 0 := (rfl)
/-- The first deviation of a path is taken first. -/
@[simp] theorem deviateAlong_cons (a : ∀ i, A i) (d : Σ i, A i) (s : List (Σ i, A i)) :
    deviateAlong a (d :: s) = deviateAlong (update a d.1 d.2) s := (rfl)
/-- The first deviator's cost change plus the cost change along the rest of the path. -/
@[simp] theorem pathCostChange_cons [Zero R] [Add R] [Sub R] (C : N → (∀ i, A i) → R)
    (a : ∀ i, A i) (d : Σ i, A i) (s : List (Σ i, A i)) :
    pathCostChange C a (d :: s) =
      (C d.1 (update a d.1 d.2) - C d.1 a) + pathCostChange C (update a d.1 d.2) s := (rfl)
/-- A joined path takes its second part from the profile that its first part reaches. -/
@[simp] theorem deviateAlong_append (a : ∀ i, A i) (s t : List (Σ i, A i)) :
    deviateAlong a (s ++ t) = deviateAlong (deviateAlong a s) t := List.foldl_append
/-- The cost change along a joined path is the sum of the cost changes along its two parts. -/
@[simp] theorem pathCostChange_append [SubNegMonoid R] (C : N → (∀ i, A i) → R) (a : ∀ i, A i)
    (s t : List (Σ i, A i)) : pathCostChange C a (s ++ t) =
      pathCostChange C a s + pathCostChange C (deviateAlong a s) t := by
  induction s generalizing a with
  | nil => simp
  | cons d s ih => simp [ih, add_assoc]
variable {C : N → (∀ i, A i) → R}
/-- Along any path, the cost change of a game with an exact potential `Φ` is the change of `Φ`. -/
theorem IsExactPotential.pathCostChange_eq_sub [AddCommGroup R] {Φ : (∀ i, A i) → R}
    (h : IsExactPotential C Φ) (s : List (Σ i, A i)) (a : ∀ i, A i) :
    pathCostChange C a s = Φ (deviateAlong a s) - Φ a := by
  induction s generalizing a with
  | nil => simp
  | cons d s ih =>
    rw [pathCostChange_cons, deviateAlong_cons, ih, h.sub_eq, add_comm (_ - Φ a),
      sub_add_sub_cancel]
/-- The four-cycle in which `i` deviates to `b`, `j` to `c`, and both return is closed. -/
theorem deviateAlong_fourCycle (a : ∀ i, A i) {i j : N} (b : A i) (c : A j) :
    deviateAlong a [⟨i, b⟩, ⟨j, c⟩, ⟨i, a i⟩, ⟨j, a j⟩] = a := by
  rcases eq_or_ne i j with rfl | hij <;> [simp; simp [update_comm hij]]
/-- The cost change along the four-cycle where `i` deviates to `b`, `j` to `c`, and both return. -/
theorem pathCostChange_fourCycle [AddCommGroup R] (C : N → (∀ i, A i) → R) (a : ∀ i, A i)
    {i j : N} (b : A i) (c : A j) :
    pathCostChange C a [⟨i, b⟩, ⟨j, c⟩, ⟨i, a i⟩, ⟨j, a j⟩] =
      (C i (update a i b) - C i a) +
        (C j (update (update a i b) j c) - C j (update a i b)) +
        (C i (update a j c) - C i (update (update a i b) j c)) +
        (C j a - C j (update a j c)) := by
  rcases eq_or_ne i j with rfl | hij
  · simp only [pathCostChange_cons, pathCostChange_nil, update_idem, update_eq_self]; abel
  have h3 : update (update (update a i b) j c) i (a i) = update a j c := by
    rw [update_comm hij, update_idem, update_eq_self_iff, update_of_ne hij]
  simp [h3, add_assoc]
variable [Finite N] [AddCommGroup R]
private theorem exists_isExactPotential_of_fourCycle
    (h4 : ∀ (a : ∀ i, A i) (i j : N), i ≠ j → ∀ (b : A i) (c : A j),
      pathCostChange C a [⟨i, b⟩, ⟨j, c⟩, ⟨i, a i⟩, ⟨j, a j⟩] = 0) :
    ∃ Φ, IsExactPotential C Φ := by
  rcases isEmpty_or_nonempty (∀ i, A i) with hA | ⟨⟨a₀⟩⟩
  · exact ⟨0, isExactPotential_iff.2 fun a ↦ hA.elim a⟩
  have key : ∀ s : Finset N, ∃ Φ : (∀ i, A i) → R,
      ∀ i ∈ s, ∀ (a : ∀ i, A i) (b : A i),
        C i (update a i b) - C i a = Φ (update a i b) - Φ a := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun i hi ↦ by simp at hi⟩
    | @insert j s hjs ih =>
      obtain ⟨Φ, hΦ⟩ := ih
      refine ⟨fun a ↦ Φ (update a j (a₀ j)) + (C j a - C j (update a j (a₀ j))), ?_⟩
      intro i hi a b; rcases Finset.mem_insert.1 hi with rfl | his
      · simp only [update_idem]
        rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
      have hij : i ≠ j := fun h ↦ hjs (h ▸ his)
      have hc := h4 a i j hij b (a₀ j)
      rw [pathCostChange_fourCycle C a] at hc
      have hih := hΦ i his (update a j (a₀ j)) b
      rw [← update_comm hij] at hih
      dsimp only
      linear_combination (norm := skip) hc + hih
      abel
  have := Fintype.ofFinite N
  obtain ⟨Φ, hΦ⟩ := key Finset.univ
  exact ⟨Φ, isExactPotential_iff.2 fun a i b ↦ hΦ i (Finset.mem_univ i) a b⟩
/-- With finitely many players, a cost game has an exact potential if and only if every closed
path of unilateral deviations has cost change zero. -/
theorem exists_isExactPotential_iff_closedPath :
    (∃ Φ, IsExactPotential C Φ) ↔
      ∀ a (s : List (Σ i, A i)), deviateAlong a s = a → pathCostChange C a s = 0 := by
  refine ⟨fun ⟨Φ, hΦ⟩ a s hs ↦ ?_, fun h ↦ ?_⟩
  · rw [hΦ.pathCostChange_eq_sub, hs, sub_self]
  exact exists_isExactPotential_of_fourCycle fun a _ _ _ b c ↦ h a _ (deviateAlong_fourCycle a b c)
/-- With finitely many players, a cost game has an exact potential if and only if every four-cycle
in which two distinct players each deviate and then return has total cost change zero. -/
theorem exists_isExactPotential_iff_fourCycle :
    (∃ Φ, IsExactPotential C Φ) ↔
      ∀ (a : ∀ i, A i) (i j : N), i ≠ j → ∀ (b : A i) (c : A j),
        (C i (update a i b) - C i a) +
          (C j (update (update a i b) j c) - C j (update a i b)) +
          (C i (update a j c) - C i (update (update a i b) j c)) +
          (C j a - C j (update a j c)) = 0 := by
  refine ⟨fun ⟨Φ, hΦ⟩ a i j _ b c ↦ ?_, fun h ↦ ?_⟩
  · rw [← pathCostChange_fourCycle C a, hΦ.pathCostChange_eq_sub, deviateAlong_fourCycle, sub_self]
  exact exists_isExactPotential_of_fourCycle fun a i j hij b c ↦
    (pathCostChange_fourCycle C a b c).trans (h a i j hij b c)
/-- Matching pennies over `ℤ` has no exact potential: from the profile where both players play
`false`, the four-cycle of players `0` and `1` has total cost change `8`. Player `0` pays `-1` when
the strategies agree and `1` otherwise, and player `1` pays the opposite. -/
theorem not_exists_isExactPotential_matchingPennies :
    ¬ ∃ Φ : (Fin 2 → Bool) → ℤ, IsExactPotential
      (fun i a ↦ if (i = 0) = (a 0 = a 1) then (-1 : ℤ) else 1) Φ := by
  intro h
  have := (exists_isExactPotential_iff_fourCycle.1 h) (fun _ ↦ false) 0 1 (by decide) true true
  revert this; decide
end TauCeti
