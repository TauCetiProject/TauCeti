/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.WithBot
public import TauCeti.Computability.Priority.TruePath
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Order.Filter.Cofinite

/-!
# Regression examples: trees of strategies and the true path

The first two examples take outcomes in `WithBot ℕᵒᵈ`, the order `∞ < ⋯ < 2 < 1 < 0` with `∞ = ⊥`,
and guesses of length one, which only record outcomes of the root.

* The least outcome taken infinitely often need not be a liminf outcome: the outcomes to its left
  must be taken finitely often in total.
* When each outcome is taken once, no outcome is taken infinitely often, and the liminf `∞` in the
  sense of the order is never taken.

The guesses `TauCeti.Examples.TruePath.alternating o` alternate at the root between the least
outcome `⊥` and `o`, and continue with ever longer tails of `⊥`. Every node visited infinitely often
has the liminf outcome `⊥`, so the true path is `⊥, ⊥, …`.

* The node `[o]`, to the right of the true path, is visited and initialized infinitely often.
-/

public section

open Set TauCeti.Priority.TruePath

namespace TauCeti.Examples.TruePath

/-- The outcome `n`, in the order in which larger numbers lie further left. -/
abbrev fin (n : ℕ) : WithBot ℕᵒᵈ := (OrderDual.toDual n : ℕᵒᵈ)

/-- A set containing the even stages is infinite. -/
private theorem infinite_of_even {S : Set ℕ} (h : ∀ s, Even s → s ∈ S) : S.Infinite :=
  Infinite.mono (s := {s | Even s}) (fun s hs => h s hs)
    (Nat.frequently_atTop_iff_infinite.1 Nat.frequently_even)

/-- A set containing the odd stages is infinite. -/
private theorem infinite_of_not_even {S : Set ℕ} (h : ∀ s, ¬ Even s → s ∈ S) : S.Infinite :=
  Infinite.mono (s := {s | Odd s}) (fun s hs => h s (Nat.not_even_iff_odd.2 hs))
    (Nat.frequently_atTop_iff_infinite.1 Nat.frequently_odd)

-- With the root's outcomes `0, 1, 0, 2, 0, 3, …`, the outcome `0` is the only one taken infinitely
-- often, but infinitely many guesses lie to its left, so the root has no liminf outcome.
example :
    let δ : ℕ → List (WithBot ℕᵒᵈ) := fun s => if Even s then [fin 0] else [fin (s / 2 + 1)]
    (visits δ [fin 0]).Infinite ∧ (∀ o ≠ fin 0, (visits δ [o]).Finite) ∧
      (leftVisits δ [] (fin 0)).Infinite ∧ ¬ ∃ o, IsLiminfOutcome δ [] o := by
  intro δ
  have h₀ : (visits δ [fin 0]).Infinite := infinite_of_even fun s hs => by simp [δ, hs]
  have h₁ : ∀ o ≠ fin 0, (visits δ [o]).Finite := by
    refine fun o ho => Set.Subsingleton.finite fun s hs t ht => ?_
    by_cases hse : Even s
    · simp [δ, hse, ho] at hs
    by_cases hte : Even t
    · simp [δ, hte, ho] at ht
    simp only [mem_visits, δ, hse, hte, ite_false, List.cons_prefix_cons, List.nil_prefix,
      and_true] at hs ht
    have h : s / 2 + 1 = t / 2 + 1 := OrderDual.toDual_inj.1 (WithBot.coe_inj.1 (hs.symm.trans ht))
    have := Nat.not_even_iff.1 hse
    have := Nat.not_even_iff.1 hte
    omega
  have h₂ : (leftVisits δ [] (fin 0)).Infinite := infinite_of_not_even fun s hs =>
    mem_leftVisits.2 ⟨fin (s / 2 + 1), WithBot.coe_lt_coe.2 (OrderDual.toDual_lt_toDual.2
      (Nat.succ_pos _)), by simp [δ, hs]⟩
  refine ⟨h₀, h₁, h₂, fun ⟨o, ho⟩ => ?_⟩
  obtain ⟨ho, hl⟩ := isLiminfOutcome_iff.1 ho
  by_cases h' : o = fin 0
  · exact h₂ (h' ▸ hl)
  · exact ho (h₁ o h')

-- With the root's outcomes `0, 1, 2, …`, no outcome is taken infinitely often, so the root has no
-- liminf outcome.
example : ¬ ∃ o, IsLiminfOutcome (fun s => [fin s]) [] o := by
  rintro ⟨o, ho⟩
  refine (isLiminfOutcome_iff.1 ho).1 (Set.Subsingleton.finite fun s hs t ht => ?_)
  simp only [List.nil_append, mem_visits, List.cons_prefix_cons, List.nil_prefix, and_true] at hs ht
  simpa [fin] using hs.symm.trans ht

/-! ### Alternating guesses with growing tails -/

section Alternating

variable {O : Type*} {o : O}

/-- The guesses `[⊥], [o, ⊥], [⊥, ⊥, ⊥], [o, ⊥, ⊥, ⊥], …`: at the root they alternate between the
least outcome and `o`, and they continue with a tail of least outcomes whose length is the stage. -/
def alternating [Bot O] (o : O) (s : ℕ) : List O := (if Even s then ⊥ else o) :: List.replicate s ⊥

/-- Unfolding lemma for `TauCeti.Examples.TruePath.alternating`. -/
theorem alternating_def [Bot O] (o : O) (s : ℕ) :
    alternating o s = (if Even s then ⊥ else o) :: List.replicate s ⊥ :=
  (rfl)

/-- Every node visited infinitely often has the liminf outcome `⊥`. -/
theorem isLiminfOutcome_alternating [Preorder O] [OrderBot O] {β : List O}
    (hβ : (visits (alternating o) β).Infinite) :
    IsLiminfOutcome (alternating o) β ⊥ := by
  have hl : leftVisits (alternating o) β ⊥ = ∅ := by ext; simp
  refine isLiminfOutcome_iff.2 ⟨?_, hl ▸ finite_empty⟩
  cases β with
  | nil => exact infinite_of_even fun s hs => by simp [alternating_def, hs]
  | cons a t =>
    -- once the tail is longer than `t`, a guess that extends `a :: t` continues it with `⊥`
    refine (hβ.sdiff (finite_le_nat t.length)).mono ?_
    rintro s ⟨hs, hts⟩
    simp only [mem_visits, alternating_def, List.cons_append, List.cons_prefix_cons,
      List.prefix_replicate_iff, List.length_append, List.length_singleton] at hs ⊢
    refine ⟨hs.1, by simpa [Nat.succ_le_iff] using hts, ?_⟩
    rw [List.replicate_succ', ← hs.2.2]

/-- The alternating guesses have a true path. -/
theorem hasLiminfs_alternating [Preorder O] [OrderBot O] (o : O) : HasLiminfs (alternating o) :=
  hasLiminfs_iff.2 fun _ hβ => ⟨⊥, isLiminfOutcome_alternating hβ⟩

/-- The true path of the alternating guesses is `⊥, ⊥, …`. -/
theorem node_alternating [Preorder O] [OrderBot O] (ho : ⊥ < o) (n : ℕ) :
    node (hasLiminfs_alternating o) n = List.replicate n ⊥ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hv, hl⟩ := isLiminfOutcome_iff.1 (isLiminfOutcome_truePath (hasLiminfs_alternating o) n)
    -- the outcome is an entry of a guess, so it is `⊥` or `o`
    obtain ⟨s, hs⟩ := hv.nonempty
    have hmem : truePath (hasLiminfs_alternating o) n = ⊥ ∨
        truePath (hasLiminfs_alternating o) n = o := by
      have := (mem_visits.1 hs).subset (List.mem_append_right _ (List.mem_singleton_self _))
      rw [alternating_def, List.mem_cons, List.mem_replicate] at this
      split_ifs at this <;> tauto
    rcases hmem with h | h
    · rw [node_succ, ih, List.replicate_succ', h]
    · -- the infinitely many visits to `⊥` lie to the left of `o`
      refine absurd (hl.subset fun s hs => mem_leftVisits.2 ⟨⊥, by rwa [h], mem_visits.1 hs⟩)
        (isLiminfOutcome_iff.1 (isLiminfOutcome_alternating (infinite_visits_node _ n))).1

/-- The node `[o]` is initialized exactly at the even stages. -/
theorem initializedAt_alternating_iff [Preorder O] [OrderBot O] (ho : ⊥ < o) {s : ℕ} :
    InitializedAt (alternating o) [o] s ↔ Even s := by
  by_cases hs : Even s <;> simp [initializedAt_iff, alternating_def, hs, ho]

-- The node `[o]` lies to the right of the true path, and is visited and initialized infinitely
-- often.
example [Preorder O] [OrderBot O] (ho : ⊥ < o) :
    LeftOf (node (hasLiminfs_alternating o) 1) [o] ∧ (visits (alternating o) [o]).Infinite ∧
      {s | InitializedAt (alternating o) [o] s}.Infinite := by
  refine ⟨by simp [node_alternating ho, ho], ?_, ?_⟩
  · exact infinite_of_not_even fun s hs => by simp [alternating_def, hs]
  · exact infinite_of_even fun s hs => (initializedAt_alternating_iff ho).2 hs

end Alternating

end TauCeti.Examples.TruePath
