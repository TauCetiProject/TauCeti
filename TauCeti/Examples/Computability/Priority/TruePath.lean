/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.WithBot
import Mathlib.Order.Preorder.Finite
import TauCeti.Computability.Priority.TruePath

/-!
# Regression examples: trees of strategies and the true path

The outcomes are `WithBot ℕᵒᵈ`, the order `∞ < ⋯ < 2 < 1 < 0` with `∞ = ⊥`, and every guess has
length one, so only the outcomes of the root matter.

* The least outcome taken infinitely often need not be a liminf outcome: the outcomes to its left
  must be taken finitely often in total.
* When each outcome is taken once, no outcome is taken infinitely often, and the liminf `∞` in the
  sense of the order is never taken.
* A node to the right of the true path may be initialized infinitely often.
-/

public section

open Set TauCeti.Priority.TruePath

namespace TauCeti.Examples.TruePath

/-- The outcome `n`, in the order in which larger numbers lie further left. -/
abbrev fin (n : ℕ) : WithBot ℕᵒᵈ := (OrderDual.toDual n : ℕᵒᵈ)

/-- A set containing the even numbers is infinite. -/
theorem infinite_of_even {S : Set ℕ} (h : ∀ s, Even s → s ∈ S) : S.Infinite :=
  Set.infinite_of_forall_exists_gt fun n => ⟨2 * (n + 1), h _ (even_two_mul _), by omega⟩

/-- A set containing the odd numbers is infinite. -/
theorem infinite_of_not_even {S : Set ℕ} (h : ∀ s, ¬ Even s → s ∈ S) : S.Infinite :=
  Set.infinite_of_forall_exists_gt fun n => ⟨2 * n + 1, h _ (by simp), by omega⟩

-- With the root's outcomes `0, 1, 0, 2, 0, 3, …`, the outcome `0` is the only one taken infinitely
-- often, but infinitely many guesses lie to its left, so the root has no liminf outcome.
example :
    let δ : ℕ → List (WithBot ℕᵒᵈ) := fun s => if Even s then [fin 0] else [fin (s / 2 + 1)]
    (visits δ [fin 0]).Infinite ∧ (∀ o ≠ fin 0, (visits δ [o]).Finite) ∧ ¬ HasLiminfs δ := by
  intro δ
  have h₀ : (visits δ [fin 0]).Infinite :=
    infinite_of_even fun s hs => by simp [δ, hs]
  have h₁ : ∀ o ≠ fin 0, (visits δ [o]).Finite := by
    refine fun o ho => Set.Subsingleton.finite fun s hs t ht => ?_
    by_cases hse : Even s
    · simp [δ, hse, ho] at hs
    by_cases hte : Even t
    · simp [δ, hte, ho] at ht
    simp only [mem_visits, δ, hse, hte, ite_false, List.cons_prefix_cons, List.nil_prefix,
      and_true] at hs ht
    have h : s / 2 + 1 = t / 2 + 1 := by simpa [fin] using hs.symm.trans ht
    have := Nat.not_even_iff.1 hse
    have := Nat.not_even_iff.1 hte
    omega
  refine ⟨h₀, h₁, fun h => ?_⟩
  obtain ⟨o, ho⟩ := hasLiminfs_iff.1 h [] (by simpa using infinite_univ)
  obtain ⟨ho, hl⟩ := isLiminfOutcome_iff.1 ho
  by_cases h' : o = fin 0
  · subst h'
    exact infinite_of_not_even (fun s hs =>
      mem_leftVisits.2 ⟨fin (s / 2 + 1), by simp [fin], by simp [δ, hs]⟩) hl
  · exact ho (h₁ o h')

-- With the root's outcomes `0, 1, 2, …`, no outcome is taken infinitely often.
example : ¬ HasLiminfs fun s => [fin s] := by
  intro h
  obtain ⟨o, ho⟩ := hasLiminfs_iff.1 h [] (by simpa using infinite_univ)
  refine (isLiminfOutcome_iff.1 ho).1 (Set.Subsingleton.finite fun s hs t ht => ?_)
  simp only [List.nil_append, mem_visits, List.cons_prefix_cons, List.nil_prefix, and_true] at hs ht
  simpa [fin] using hs.symm.trans ht

-- With guesses alternating between `∞` and `0` at the root, `∞` is the liminf outcome, and the node
-- `0` to its right is visited and initialized infinitely often.
example :
    let δ : ℕ → List (WithBot ℕᵒᵈ) := fun s => if Even s then [⊥] else [fin 0]
    IsLiminfOutcome δ [] ⊥ ∧ (visits δ [fin 0]).Infinite ∧
      {s | InitializedAt δ [fin 0] s}.Infinite := by
  intro δ
  refine ⟨isLiminfOutcome_iff.2 ⟨infinite_of_even fun s hs => by simp [δ, hs], ?_⟩,
    infinite_of_not_even fun s hs => by simp [δ, hs],
    infinite_of_even fun s hs => initializedAt_iff.2 (leftOf_iff.2
      ⟨[], fin 0, ⊥, WithBot.bot_lt_coe _, by simp [δ, hs], by simp⟩)⟩
  convert finite_empty
  exact eq_empty_of_forall_notMem fun s hs =>
    (mem_leftVisits.1 hs).elim fun o ho => not_lt_bot ho.1

end TauCeti.Examples.TruePath
