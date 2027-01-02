/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BallsIntoBins.Greedy.Basic

/-!
# Counts of high-load greedy offers

The load before a greedy placement is the minimum load among its offered bins. For a
fixed history and current vector, count the offer tuples leading to a chosen load at
least a given integer, and those leading to a load exactly that integer.

These counts are inputs to the layered induction for balanced allocations.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace TauCeti.Probability

variable {n d : ℕ} {G : AllocationRule n d}

/-- The bin chosen by a greedy rule has prior load at least `k` exactly when every
offered bin has prior load at least `k`. -/
theorem IsGreedy.le_choice_load_iff (hG : IsGreedy G) (t : ℕ)
    (h : Fin t → Fin d → Fin n) (L : Fin n → ℕ) (ch : Fin d → Fin n) (k : ℕ) :
    k ≤ L (ch (G t h L ch)) ↔ ∀ j, k ≤ L (ch j) :=
  ⟨fun hk j ↦ hk.trans ((isGreedy_iff.mp hG) t h L ch j), fun hk ↦ hk _⟩

/-- At fixed history and load vector, the number of offers for which a greedy rule
chooses a bin of prior load at least `k` is the `d`th power of the number of such bins. -/
theorem IsGreedy.card_filter_le_choice_load (hG : IsGreedy G) (t : ℕ)
    (h : Fin t → Fin d → Fin n) (L : Fin n → ℕ) (k : ℕ) :
    #{ch : Fin d → Fin n | k ≤ L (ch (G t h L ch))} = (#{j : Fin n | k ≤ L j}) ^ d := by
  have heq : ({ch : Fin d → Fin n | k ≤ L (ch (G t h L ch))} : Finset _) =
      Fintype.piFinset (fun _ : Fin d ↦ {j : Fin n | k ≤ L j}) := by
    ext ch
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact hG.le_choice_load_iff t h L ch k
  rw [heq, Fintype.card_piFinset_const]

/-- The number of offers for which a greedy rule chooses a bin of prior load exactly
`k` is the difference of the powers for the two adjacent load thresholds. -/
theorem IsGreedy.card_filter_choice_load_eq (hG : IsGreedy G) (t : ℕ)
    (h : Fin t → Fin d → Fin n) (L : Fin n → ℕ) (k : ℕ) :
    #{ch : Fin d → Fin n | L (ch (G t h L ch)) = k} =
      (#{j : Fin n | k ≤ L j}) ^ d - (#{j : Fin n | k + 1 ≤ L j}) ^ d := by
  let s : Finset (Fin d → Fin n) := {ch | k ≤ L (ch (G t h L ch))}
  let u : Finset (Fin d → Fin n) := {ch | k + 1 ≤ L (ch (G t h L ch))}
  have hsub : u ⊆ s := by
    intro ch hc
    simp only [u, s, mem_filter, mem_univ, true_and] at hc ⊢
    omega
  have heq : ({ch : Fin d → Fin n | L (ch (G t h L ch)) = k} : Finset _) = s \ u := by
    ext ch
    simp only [s, u, mem_sdiff, mem_filter, mem_univ, true_and]
    omega
  rw [heq, card_sdiff_of_subset hsub]
  simp only [s, u, hG.card_filter_le_choice_load]

end TauCeti.Probability
