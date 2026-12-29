/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice

/-!
# Suprema of extended natural numbers

A graph invariant such as edge connectivity is often defined as the supremum in `ℕ∞` of the
natural thresholds `n` at which some property `P n` holds. When `P` is antitone (a property at `n`
implies it at every smaller threshold) and holds at `0`, the supremum recovers the property:
`(k : ℕ∞) ≤ ⨆ (n : ℕ) (_ : P n), (n : ℕ∞)` exactly when `P k`.

In `WithBot ℕ∞`, a natural number lies below the supremum of a family exactly when it lies below one
of its members, and addition distributes over the supremum of any family, including an empty family.
-/

public section

namespace Antitone

/-- For an antitone predicate on `ℕ` holding at `0`, a natural number is at most the supremum in
`ℕ∞` of the natural numbers satisfying the predicate exactly when it satisfies the predicate. -/
theorem natCast_le_iSup_iff {P : ℕ → Prop} (hP : Antitone P) (h0 : P 0) {k : ℕ} :
    (k : ℕ∞) ≤ ⨆ (n : ℕ) (_ : P n), (n : ℕ∞) ↔ P k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ le_iSup₂_of_le k hk le_rfl⟩
  cases k with
  | zero => exact h0
  | succ k =>
    have hlt : (k : ℕ∞) < ⨆ (n : ℕ) (_ : P n), (n : ℕ∞) :=
      (ENat.natCast_lt_natCast.mpr k.lt_succ_self).trans_le hk
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hPn, hkn⟩ := lt_iSup_iff.mp hn
    exact hP (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hkn)) hPn

end Antitone

/-- A natural number is at most a supremum in `WithBot ℕ∞` exactly when it is at most one of the
terms. The family may be empty, and `n` may be `0`. -/
theorem ENat.WithBot.natCast_le_iSup_iff {ι : Sort*} {f : ι → WithBot ℕ∞} {n : ℕ} :
    (n : WithBot ℕ∞) ≤ ⨆ i, f i ↔ ∃ i, (n : WithBot ℕ∞) ≤ f i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi.trans (le_iSup f i)⟩
  by_contra! hf
  refine h.not_gt ?_
  cases n with
  | zero =>
    simp only [Nat.cast_zero, WithBot.lt_zero_iff_eq_bot] at hf ⊢
    simp [hf]
  | succ n =>
    simp only [Nat.cast_add, Nat.cast_one, ENat.WithBot.lt_add_one_iff] at hf ⊢
    exact iSup_le hf

/-- Addition in `WithBot ℕ∞` preserves arbitrary suprema, including the empty supremum. -/
theorem WithBot.add_iSup_enat {ι : Sort*} (a : WithBot ℕ∞) (f : ι → WithBot ℕ∞) :
    a + ⨆ i, f i = ⨆ i, a + f i := by
  cases a with
  | bot => simp
  | coe a =>
    let g (i : {i // f i ≠ ⊥}) := (f i.val).unbot i.property
    have hg (i : {i // f i ≠ ⊥}) : (g i : WithBot ℕ∞) = f i.val := WithBot.coe_unbot _ _
    refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add le_rfl (le_iSup f i))
    rw [← iSup_ne_bot_subtype f]
    simp_rw [← hg]
    cases isEmpty_or_nonempty {i // f i ≠ ⊥} with
    | inl h => simp
    | inr h =>
      rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithBot.coe_add, ENat.add_iSup,
        WithBot.coe_iSup (OrderTop.bddAbove _)]
      exact iSup_le fun i ↦ by
        simpa only [WithBot.coe_add, hg] using le_iSup (fun j ↦ (a : WithBot ℕ∞) + f j) i.val
