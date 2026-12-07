/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language
public import TauCeti.Computability.BitStringEncoding
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Polynomial time and polynomial-time reductions

The time bound for a function on bit strings is measured on Mathlib's finite stack Turing
machines, in the length of the input string. NP certificates are sent to the verifier with
the input using the self-delimiting pairing of bit strings.
-/

public section

namespace TauCeti.Computability

/-- A bit-string function is polynomial-time computable if a TM2 machine computes it in a
polynomial number of steps in its input length. -/
def IsPolyTime (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f)

/-- The machine witness for polynomial-time computability of a bit-string function. -/
theorem isPolyTime_iff {f : List Bool → List Bool} :
    IsPolyTime f ↔ Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) := by
  rfl

/-- The identity function is computable in polynomial time. -/
theorem IsPolyTime.id : IsPolyTime (id : List Bool → List Bool) :=
  ⟨Turing.idComputableInPolyTime _root_.id⟩

/-- A language has a polynomial-time decider with acceptance output `[true]`. -/
def InP (L : Language Bool) : Prop :=
  ∃ f, IsPolyTime f ∧ ∀ x, x ∈ L ↔ f x = [true]

/-- The polynomial-time decider characterizing membership in `L`. -/
theorem inP_iff {L : Language Bool} :
    InP L ↔ ∃ f, IsPolyTime f ∧ ∀ x, x ∈ L ↔ f x = [true] := by rfl

/-- A language has polynomially bounded certificates checkable in polynomial time. -/
def InNP (L : Language Bool) : Prop :=
  ∃ R : Language Bool, InP R ∧ ∃ p : Polynomial ℕ, ∀ x,
    x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ BitString.pair x w ∈ R

/-- The verifier and certificate-length bound for a language in NP. -/
theorem inNP_iff {L : Language Bool} :
    InNP L ↔ ∃ R : Language Bool, InP R ∧ ∃ p : Polynomial ℕ, ∀ x,
      x ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ BitString.pair x w ∈ R := by rfl

/-- A polynomial-time many-one reduction maps membership in `L` to membership in `M`. -/
@[expose]
def PolyTimeReducible (L M : Language Bool) : Prop :=
  ∃ f, IsPolyTime f ∧ ∀ x, x ∈ L ↔ f x ∈ M

@[refl]
theorem PolyTimeReducible.refl (L : Language Bool) : PolyTimeReducible L L :=
  ⟨id, IsPolyTime.id, fun _ => Iff.rfl⟩

/-- Every language in NP is polynomial-time many-one reducible to an NP-hard language. -/
@[expose]
def NPHard (M : Language Bool) : Prop := ∀ L, InNP L → PolyTimeReducible L M

/-- An NP-complete language is a member of NP and is NP-hard. -/
@[expose]
def NPComplete (M : Language Bool) : Prop := InNP M ∧ NPHard M

end TauCeti.Computability
