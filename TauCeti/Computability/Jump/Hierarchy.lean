/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TuringDegree

/-!
# Columns and initial segments of coded hierarchies

A set `J : Set ℕ` can encode a family of sets indexed by `ℕ` via Mathlib's pairing function
`Nat.pair`. This file defines the `a`-th column `col J a = {n | Nat.pair a n ∈ J}` and, for any
binary relation `lt` on `ℕ`, the strict initial segment `below lt J a = {p ∈ J | lt p.unpair.1 a}`,
together with the basic Turing reducibility of each column to `J`.

## Main definitions

* `TauCeti.JumpHierarchy.col`: the `a`-th column `{n | Nat.pair a n ∈ J}` of a coded hierarchy.
* `TauCeti.JumpHierarchy.below`: the part `{p ∈ J | lt p.unpair.1 a}` in columns strictly below
  `a`.

## Main results

* `TauCeti.JumpHierarchy.mem_col`, `TauCeti.JumpHierarchy.mem_below`: membership
  characterizations.
* `TauCeti.JumpHierarchy.col_turingReducible`: every column of a set reduces to the set.
-/

public section

namespace TauCeti.JumpHierarchy

/-- The `a`-th column `{n | Nat.pair a n ∈ J}` of a coded hierarchy `J`. -/
def col (J : Set ℕ) (a : ℕ) : Set ℕ :=
  {n | Nat.pair a n ∈ J}

/-- Membership in column `a` of `J`. -/
@[simp]
theorem mem_col {J : Set ℕ} {a n : ℕ} : n ∈ col J a ↔ Nat.pair a n ∈ J :=
  Iff.rfl

/-- The part `{p ∈ J | lt p.unpair.1 a}` of `J` in columns strictly below `a`. -/
def below (lt : ℕ → ℕ → Prop) (J : Set ℕ) (a : ℕ) : Set ℕ :=
  {p | p ∈ J ∧ lt p.unpair.1 a}

/-- Membership in `below lt J a`. -/
@[simp]
theorem mem_below {lt : ℕ → ℕ → Prop} {J : Set ℕ} {a p : ℕ} :
    p ∈ below lt J a ↔ p ∈ J ∧ lt p.unpair.1 a :=
  Iff.rfl

/-- Every column `col J a` is Turing reducible to `J`. -/
theorem col_turingReducible (J : Set ℕ) (a : ℕ) :
    TuringReducible (col J a).oracle J.oracle :=
  J.oracle_preimage_turingReducible
    (Primrec₂.natPair.comp (Primrec.const a) Primrec.id).to_comp

end TauCeti.JumpHierarchy
