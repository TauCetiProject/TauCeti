/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Fib.Zeckendorf

/-!
# Entries of Zeckendorf representations

A Zeckendorf representation (`List.IsZeckendorfRep`) is a list of indices in which each entry
exceeds the next by at least `2` and the last entry is at least `2`. This file unfolds that chain
condition at the head of the list (`List.isZeckendorfRep_cons_iff`) and bounds every entry below
by `2` (`List.IsZeckendorfRep.two_le`). These are the facts needed to read a Zeckendorf
representation `l` as the digit string with a `1` at each position `i - 1` for `i ∈ l`, for
instance to identify it with the Ostrowski representation for the golden ratio.
-/

public section

namespace List

/-- `a :: l` is a Zeckendorf representation exactly when `l` is one, `a ≥ 2`, and every entry of
`l` is at most `a - 2`. -/
theorem isZeckendorfRep_cons_iff {a : ℕ} {l : List ℕ} :
    (a :: l).IsZeckendorfRep ↔ 2 ≤ a ∧ (∀ i ∈ l, i + 2 ≤ a) ∧ l.IsZeckendorfRep := by
  -- The chain relation is transitive, so the chain condition is a pairwise condition.
  have : Trans (fun a b : ℕ ↦ b + 2 ≤ a) (fun a b ↦ b + 2 ≤ a) (fun a b ↦ b + 2 ≤ a) :=
    ⟨fun hab hbc ↦ by omega⟩
  simp only [IsZeckendorfRep, cons_append, isChain_iff_pairwise, pairwise_cons, mem_append,
    mem_singleton, or_imp, forall_and, forall_eq, zero_add]
  tauto

/-- Every entry of a Zeckendorf representation is at least `2`. -/
theorem IsZeckendorfRep.two_le {l : List ℕ} (hl : l.IsZeckendorfRep) {i : ℕ} (hi : i ∈ l) :
    2 ≤ i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨ha, -, hl⟩ := isZeckendorfRep_cons_iff.1 hl
    rcases mem_cons.1 hi with rfl | hi
    exacts [ha, ih hl hi]

end List
