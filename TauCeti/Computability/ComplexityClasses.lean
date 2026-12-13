/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language
public import TauCeti.Computability.BitString.Pairing
public import TauCeti.Computability.PolyTime

/-!
# Polynomial-time languages and reductions

This file defines P, NP, polynomial-time many-one reductions, NP-hardness and NP-completeness
for binary languages. A verifier receives its input and certificate through the self-delimiting
pairing of words. The certificate bound is polynomial in the input length.
-/

public section

namespace TauCeti.Computability

/-- A language has a polynomial-time decider with acceptance output `[true]`. -/
def InP (L : Language Bool) : Prop :=
  ∃ f, IsPolyTime f ∧ ∀ x, x ∈ L ↔ f x = [true]

/-- Membership in P is witnessed by a polynomial-time decider. -/
theorem inP_iff {L : Language Bool} :
    InP L ↔ ∃ f, IsPolyTime f ∧ ∀ x, x ∈ L ↔ f x = [true] := (Iff.rfl)

/-- A language has polynomially bounded certificates checkable in polynomial time. -/
def InNP (L : Language Bool) : Prop :=
  ∃ R : Language Bool, InP R ∧ ∃ p : Polynomial ℕ, ∀ x,
    x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ BitString.pair x w ∈ R

/-- Membership in NP is witnessed by a verifier and a polynomial certificate bound. -/
theorem inNP_iff {L : Language Bool} :
    InNP L ↔ ∃ R : Language Bool, InP R ∧ ∃ p : Polynomial ℕ, ∀ x,
      x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ BitString.pair x w ∈ R := (Iff.rfl)

/-- A polynomial-time many-one reduction maps membership in `L` to membership in `M`. -/
def PolyTimeReducible (L M : Language Bool) : Prop :=
  ∃ f, IsPolyTime f ∧ ∀ x, x ∈ L ↔ f x ∈ M

/-- A reduction is witnessed by a polynomial-time map preserving membership. -/
theorem polyTimeReducible_iff {L M : Language Bool} :
    PolyTimeReducible L M ↔ ∃ f, IsPolyTime f ∧ ∀ x, x ∈ L ↔ f x ∈ M := (Iff.rfl)

/-- Every language in NP is polynomial-time many-one reducible to an NP-hard language. -/
def NPHard (M : Language Bool) : Prop := ∀ L, InNP L → PolyTimeReducible L M

/-- NP-hardness supplies a many-one reduction from each language in NP. -/
theorem npHard_iff {M : Language Bool} :
    NPHard M ↔ ∀ L, InNP L → PolyTimeReducible L M := (Iff.rfl)

/-- An NP-complete language is a member of NP and is NP-hard. -/
def NPComplete (M : Language Bool) : Prop := InNP M ∧ NPHard M

/-- NP-completeness is the conjunction of membership in NP and NP-hardness. -/
theorem npComplete_iff {M : Language Bool} : NPComplete M ↔ InNP M ∧ NPHard M := (Iff.rfl)

end TauCeti.Computability
