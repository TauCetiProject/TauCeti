/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even

/-!
# Quotient exponent conditions

The predicates `E1QuotientExponent` and `E2QuotientExponent` record the arithmetic
bounds for the higher-power quotient construction (QH, Remark 4.23; KU, Examples 6.8–6.9).
They use only natural-number inequalities and parity, with no primality assumption.
-/

namespace TauCeti

/-- The arithmetic exponent condition for an E₁ quotient: at `p = 2` the
exponent is even and at least four; otherwise it is at least two. -/
public def E1QuotientExponent (p α : ℕ) : Prop :=
  if p = 2 then Even α ∧ 4 ≤ α else 2 ≤ α

/-- The arithmetic exponent condition for an E₂ quotient: at `p = 2` the
exponent is even and at least six; otherwise it is at least three. -/
public def E2QuotientExponent (p α : ℕ) : Prop :=
  if p = 2 then Even α ∧ 6 ≤ α else 3 ≤ α

/-- Compute `E1QuotientExponent` using the bound for the given `p`. -/
@[simp]
public theorem E1QuotientExponent_apply (p α : ℕ) :
    E1QuotientExponent p α = (if p = 2 then Even α ∧ 4 ≤ α else 2 ≤ α) := propext Iff.rfl

/-- Compute `E2QuotientExponent` using the bound for the given `p`. -/
@[simp]
public theorem E2QuotientExponent_apply (p α : ℕ) :
    E2QuotientExponent p α = (if p = 2 then Even α ∧ 6 ≤ α else 3 ≤ α) := propext Iff.rfl

/-- `E1QuotientExponent` requires at least two for every `p`, with the
additional evenness and lower bound of four only at `p = 2`.
This is not a simp lemma: `E1QuotientExponent_apply` keeps the conditional as the
normal form so simplification can select a branch when `p` is known. -/
public theorem e1QuotientExponent_iff (p α : ℕ) :
    E1QuotientExponent p α ↔ 2 ≤ α ∧ (p = 2 → Even α ∧ 4 ≤ α) := by
  by_cases hp : p = 2
  · rw [E1QuotientExponent_apply, ite_eq_left hp]
    constructor
    · intro h
      have hlower : 2 ≤ α := Nat.le_trans (by decide : 2 ≤ 4) h.2
      exact ⟨hlower, fun _ ↦ h⟩
    · exact fun h ↦ h.2 hp
  · rw [E1QuotientExponent_apply, ite_eq_right hp]
    simp only [hp, false_implies, and_true]

/-- `E2QuotientExponent` requires at least three for every `p`, with the
additional evenness and lower bound of six only at `p = 2`.
This is not a simp lemma: `E2QuotientExponent_apply` keeps the conditional as the
normal form so simplification can select a branch when `p` is known. -/
public theorem e2QuotientExponent_iff (p α : ℕ) :
    E2QuotientExponent p α ↔ 3 ≤ α ∧ (p = 2 → Even α ∧ 6 ≤ α) := by
  by_cases hp : p = 2
  · rw [E2QuotientExponent_apply, ite_eq_left hp]
    constructor
    · intro h
      have hlower : 3 ≤ α := Nat.le_trans (by decide : 3 ≤ 6) h.2
      exact ⟨hlower, fun _ ↦ h⟩
    · exact fun h ↦ h.2 hp
  · rw [E2QuotientExponent_apply, ite_eq_right hp]
    simp only [hp, false_implies, and_true]

/-- The stronger bounds in `E2QuotientExponent` imply `E1QuotientExponent`
for all natural `p` and `α`. -/
public theorem e2QuotientExponent_implies_e1 {p α : ℕ}
    (h : E2QuotientExponent p α) : E1QuotientExponent p α := by
  have hbounds := (e2QuotientExponent_iff p α).1 h
  apply (e1QuotientExponent_iff p α).2
  refine ⟨Nat.le_trans (by decide : 2 ≤ 3) hbounds.1, ?_⟩
  intro hp
  obtain ⟨heven, hsix⟩ := hbounds.2 hp
  exact ⟨heven, Nat.le_trans (by decide : 4 ≤ 6) hsix⟩

end TauCeti
