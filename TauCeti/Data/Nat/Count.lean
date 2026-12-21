/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Count

/-!
# Counting the solutions of an antitone predicate

The natural numbers satisfying an antitone predicate `p` form an initial segment, so the numbers
`k < n` satisfying `p` are exactly the numbers `k < Nat.count p n`.
-/

public section

/-- For an antitone predicate `p`, the numbers below `Nat.count p n` are the numbers `k < n` which
satisfy `p`. -/
theorem Nat.lt_count_iff_of_antitone {p : ℕ → Prop} [DecidablePred p] (hp : Antitone p) {k n : ℕ} :
    k < n.count p ↔ k < n ∧ p k := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : p n
    · have h : (n + 1).count p = n + 1 :=
        Nat.count_iff_forall.2 fun m hm ↦ hp (Nat.lt_succ_iff.1 hm) hn
      rw [h]
      exact ⟨fun hk ↦ ⟨hk, hp (Nat.lt_succ_iff.1 hk) hn⟩, And.left⟩
    · rw [Nat.count_succ_eq_count_iff.2 hn, ih]
      grind
