/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString

/-!
# The seven cases for the sums of two roots

For two roots `α` and `β` of a finite crystallographic root pairing, this file separates the
possible sets of roots among `α + β`, `2α + β`, `α + 2β`, `3α + β` and `α + 3β` into seven cases,
and proves that every pair of roots is in exactly one of them. For a pairing with a table of
Chevalley constants and two roots with `α + β ≠ 0`, these are the cases of the Chevalley commutator
formula, which writes the commutator of the root subgroups of `α` and `β` as a product of elements
of the root subgroups of the roots that the case lists below.

With `γ = α + β`, the cases are:

* `none`: `γ` is no root;
* `single`: `γ` is a root, and `α + γ` and `β + γ` are none;
* `double`: `γ` and `δ = α + γ` are roots, and `β + γ` and `α + δ` are none;
* `reverseDouble`: the case `double` with `α` and `β` exchanged;
* `shortPair`: `γ`, `δ = α + γ` and `ε = γ + β` are roots; then `α` and `β` are short roots of a
  subsystem of type `G₂`;
* `triple`: `γ`, `δ = α + γ` and `ε = α + δ` are roots; then `α` is a short and `β` a long root of
  a subsystem of type `G₂`, and `δ + γ` is a root also;
* `reverseTriple`: the case `triple` with `α` and `β` exchanged.

The root pairing may be reducible or non-reduced, and `α` and `β` may be equal or opposite.
Opposite roots are in the case `none`, since zero is no root, but the commutator formula does not
apply to them, and their root subgroups need not commute.

## Main definitions

* `TauCeti.RootSumCase`: the names of the seven cases.
* `RootPairing.IsRootSumCase`: the pair of roots `α`, `β` is in a given case.

## Main results

* `RootPairing.existsUnique_isRootSumCase`: exactly one of the seven cases holds.
* `RootPairing.isRootSumCase_swap_iff`: the exchange of `α` and `β` exchanges the cases.
* `RootPairing.IsRootSumCase.exists_of_triple`: the four sums that are roots in the case `triple`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
* R. W. Carter, *Simple Groups of Lie Type*, §4.1 and Theorem 5.2.2.
-/

public section

open Set

namespace TauCeti

/-- The seven cases for the roots among the sums `α + β`, `2α + β`, `α + 2β`, `3α + β` and
`α + 3β` of two roots `α` and `β`. The meaning of each case is `RootPairing.IsRootSumCase`. -/
inductive RootSumCase
  /-- `α + β` is no root. -/
  | none
  /-- `α + β` is a root, and `2α + β` and `α + 2β` are none. -/
  | single
  /-- `α + β` and `2α + β` are roots, and `α + 2β` and `3α + β` are none. -/
  | double
  /-- `α + β` and `α + 2β` are roots, and `2α + β` and `α + 3β` are none. -/
  | reverseDouble
  /-- `α + β`, `2α + β` and `α + 2β` are roots. -/
  | shortPair
  /-- `α + β`, `2α + β` and `3α + β` are roots. -/
  | triple
  /-- `α + β`, `α + 2β` and `α + 3β` are roots. -/
  | reverseTriple
  deriving DecidableEq

namespace RootSumCase

/-- The case of the pair `β`, `α`, given the case of the pair `α`, `β`. -/
def swap : RootSumCase → RootSumCase
  | none => none
  | single => single
  | double => reverseDouble
  | reverseDouble => double
  | shortPair => shortPair
  | triple => reverseTriple
  | reverseTriple => triple

@[simp] theorem swap_none : swap none = none := (rfl)
@[simp] theorem swap_single : swap single = single := (rfl)
@[simp] theorem swap_double : swap double = reverseDouble := (rfl)
@[simp] theorem swap_reverseDouble : swap reverseDouble = double := (rfl)
@[simp] theorem swap_shortPair : swap shortPair = shortPair := (rfl)
@[simp] theorem swap_triple : swap triple = reverseTriple := (rfl)
@[simp] theorem swap_reverseTriple : swap reverseTriple = triple := (rfl)

/-- Exchanging the two roots twice gives the case back. -/
@[simp] theorem swap_swap (s : RootSumCase) : s.swap.swap = s := by cases s <;> simp

end RootSumCase

end TauCeti

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section Defs

variable (P : RootPairing ι R M N) (α β : ι)

/-- The pair of roots `α`, `β` is in the case `s`: the sums of `α` and `β` that the case names are
roots, and the sums that it excludes are none. -/
def IsRootSumCase : RootSumCase → Prop
  | .none => P.root α + P.root β ∉ range P.root
  | .single => ∃ γ, P.root γ = P.root α + P.root β ∧
      P.root α + P.root γ ∉ range P.root ∧ P.root β + P.root γ ∉ range P.root
  | .double => ∃ γ δ, P.root γ = P.root α + P.root β ∧ P.root δ = P.root α + P.root γ ∧
      P.root β + P.root γ ∉ range P.root ∧ P.root α + P.root δ ∉ range P.root
  | .reverseDouble => ∃ γ δ, P.root γ = P.root α + P.root β ∧ P.root δ = P.root β + P.root γ ∧
      P.root α + P.root γ ∉ range P.root ∧ P.root β + P.root δ ∉ range P.root
  | .shortPair => ∃ γ δ ε, P.root γ = P.root α + P.root β ∧ P.root δ = P.root α + P.root γ ∧
      P.root ε = P.root γ + P.root β
  | .triple => ∃ γ δ ε, P.root γ = P.root α + P.root β ∧ P.root δ = P.root α + P.root γ ∧
      P.root ε = P.root α + P.root δ
  | .reverseTriple => ∃ γ δ ε, P.root γ = P.root α + P.root β ∧ P.root δ = P.root β + P.root γ ∧
      P.root ε = P.root β + P.root δ

variable {P α β}

/-- The case `none`: `α + β` is no root. -/
@[simp] theorem isRootSumCase_none_iff :
    P.IsRootSumCase α β .none ↔ P.root α + P.root β ∉ range P.root := by rfl

/-- The case `single`: `γ = α + β` is a root, and `α + γ` and `β + γ` are none. -/
theorem isRootSumCase_single_iff :
    P.IsRootSumCase α β .single ↔ ∃ γ, P.root γ = P.root α + P.root β ∧
      P.root α + P.root γ ∉ range P.root ∧ P.root β + P.root γ ∉ range P.root := by rfl

/-- The case `double`: `γ = α + β` and `δ = α + γ` are roots, and `β + γ` and `α + δ` are none. -/
theorem isRootSumCase_double_iff :
    P.IsRootSumCase α β .double ↔ ∃ γ δ, P.root γ = P.root α + P.root β ∧
      P.root δ = P.root α + P.root γ ∧
      P.root β + P.root γ ∉ range P.root ∧ P.root α + P.root δ ∉ range P.root := by rfl

/-- The case `reverseDouble`: `γ = α + β` and `δ = β + γ` are roots, and `α + γ` and `β + δ` are
none. -/
theorem isRootSumCase_reverseDouble_iff :
    P.IsRootSumCase α β .reverseDouble ↔ ∃ γ δ, P.root γ = P.root α + P.root β ∧
      P.root δ = P.root β + P.root γ ∧
      P.root α + P.root γ ∉ range P.root ∧ P.root β + P.root δ ∉ range P.root := by rfl

/-- The case `shortPair`: `γ = α + β`, `δ = α + γ` and `ε = γ + β` are roots. -/
theorem isRootSumCase_shortPair_iff :
    P.IsRootSumCase α β .shortPair ↔ ∃ γ δ ε, P.root γ = P.root α + P.root β ∧
      P.root δ = P.root α + P.root γ ∧ P.root ε = P.root γ + P.root β := by rfl

/-- The case `triple`: `γ = α + β`, `δ = α + γ` and `ε = α + δ` are roots. -/
theorem isRootSumCase_triple_iff :
    P.IsRootSumCase α β .triple ↔ ∃ γ δ ε, P.root γ = P.root α + P.root β ∧
      P.root δ = P.root α + P.root γ ∧ P.root ε = P.root α + P.root δ := by rfl

/-- The case `reverseTriple`: `γ = α + β`, `δ = β + γ` and `ε = β + δ` are roots. -/
theorem isRootSumCase_reverseTriple_iff :
    P.IsRootSumCase α β .reverseTriple ↔ ∃ γ δ ε, P.root γ = P.root α + P.root β ∧
      P.root δ = P.root β + P.root γ ∧ P.root ε = P.root β + P.root δ := by rfl

/-- The pair `β`, `α` is in the exchanged case. -/
theorem IsRootSumCase.swap {s : RootSumCase} (h : P.IsRootSumCase α β s) :
    P.IsRootSumCase β α s.swap := by
  cases s
  case none => simpa [add_comm] using h
  case shortPair =>
    obtain ⟨γ, δ, ε, hγ, hδ, hε⟩ := h
    exact ⟨γ, ε, δ, hγ.trans (add_comm _ _), hε.trans (add_comm _ _), hδ.trans (add_comm _ _)⟩
  case single =>
    obtain ⟨γ, hγ, hα, hβ⟩ := h
    exact ⟨γ, hγ.trans (add_comm _ _), hβ, hα⟩
  all_goals
    simpa only [RootSumCase.swap_double, RootSumCase.swap_reverseDouble, RootSumCase.swap_triple,
      RootSumCase.swap_reverseTriple, isRootSumCase_double_iff, isRootSumCase_reverseDouble_iff,
      isRootSumCase_triple_iff, isRootSumCase_reverseTriple_iff,
      add_comm (P.root β) (P.root α)] using h

/-- The exchange of `α` and `β` exchanges the cases. -/
@[simp] theorem isRootSumCase_swap_iff {s : RootSumCase} :
    P.IsRootSumCase β α s.swap ↔ P.IsRootSumCase α β s :=
  ⟨fun h ↦ by simpa using h.swap, .swap⟩

/-- Every pair of roots is in one of the seven cases. -/
private theorem exists_isRootSumCase (P : RootPairing ι R M N) (α β : ι) :
    ∃ s, P.IsRootSumCase α β s := by
  by_cases hγ : P.root α + P.root β ∈ range P.root
  swap
  · exact ⟨.none, hγ⟩
  obtain ⟨γ, hγ⟩ := hγ
  by_cases hα : P.root α + P.root γ ∈ range P.root <;>
    by_cases hβ : P.root β + P.root γ ∈ range P.root
  · obtain ⟨δ, hδ⟩ := hα
    obtain ⟨ε, hε⟩ := hβ
    exact ⟨.shortPair, γ, δ, ε, hγ, hδ, hε.trans (add_comm _ _)⟩
  · obtain ⟨δ, hδ⟩ := hα
    by_cases hαδ : P.root α + P.root δ ∈ range P.root
    · obtain ⟨ε, hε⟩ := hαδ
      exact ⟨.triple, γ, δ, ε, hγ, hδ, hε⟩
    · exact ⟨.double, γ, δ, hγ, hδ, hβ, hαδ⟩
  · obtain ⟨δ, hδ⟩ := hβ
    by_cases hβδ : P.root β + P.root δ ∈ range P.root
    · obtain ⟨ε, hε⟩ := hβδ
      exact ⟨.reverseTriple, γ, δ, ε, hγ, hδ, hε⟩
    · exact ⟨.reverseDouble, γ, δ, hγ, hδ, hα, hβδ⟩
  · exact ⟨.single, γ, hγ, hα, hβ⟩

end Defs

variable [CharZero R] [IsDomain R] (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic]
  {α β : ι}

/-- In the case `triple`, the four sums `γ = α + β`, `δ = 2α + β`, `ε = 3α + β` and
`ζ = 3α + 2β` with `ζ = δ + γ` are all roots. -/
theorem IsRootSumCase.exists_of_triple {P : RootPairing ι R M N} [P.IsCrystallographic]
    (h : P.IsRootSumCase α β .triple) :
    ∃ γ δ ε ζ, P.root γ = P.root α + P.root β ∧ P.root δ = P.root α + P.root γ ∧
      P.root ε = P.root α + P.root δ ∧ P.root ζ = P.root δ + P.root γ := by
  obtain ⟨γ, δ, ε, hγ, hδ, hε⟩ := h
  obtain ⟨ζ, hζ⟩ := root_add_root_mem_range_root_of_three_le_chainTopCoeff
    (P.three_le_chainTopCoeff_of_root_eq_add hγ hδ hε) hγ hδ
  exact ⟨γ, δ, ε, ζ, hγ, hδ, hε, hζ⟩

/-- In the case `reverseTriple`, the four sums `γ = α + β`, `δ = α + 2β`, `ε = α + 3β` and
`ζ = 2α + 3β` with `ζ = δ + γ` are all roots. -/
theorem IsRootSumCase.exists_of_reverseTriple {P : RootPairing ι R M N} [P.IsCrystallographic]
    (h : P.IsRootSumCase α β .reverseTriple) :
    ∃ γ δ ε ζ, P.root γ = P.root α + P.root β ∧ P.root δ = P.root β + P.root γ ∧
      P.root ε = P.root β + P.root δ ∧ P.root ζ = P.root δ + P.root γ := by
  rw [← isRootSumCase_swap_iff, RootSumCase.swap_reverseTriple] at h
  simpa only [add_comm (P.root β) (P.root α)] using h.exists_of_triple

/-- In a triple chain `β`, `α + β`, `2α + β`, `3α + β` the sum `α + 2β` is no root. -/
private theorem root_add_root_notMem_of_triple {γ δ ε : ι} (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root α + P.root δ) :
    P.root β + P.root γ ∉ range P.root := by
  obtain ⟨ζ, hζ⟩ := root_add_root_mem_range_root_of_three_le_chainTopCoeff
    (P.three_le_chainTopCoeff_of_root_eq_add hγ hδ hε) hγ hδ
  exact (root_add_root_notMem_range_root_and_ne_zero_of_triple_chain hγ hδ hε hζ).2.2.1.1

/-- What each case says of the five sums, without the names of the roots, with the exclusion of
`α + 2β` in a triple chain. -/
private theorem IsRootSumCase.sums {s : RootSumCase} (h : P.IsRootSumCase α β s) :
    let Φ := range P.root
    let γ := P.root α + P.root β
    match s with
    | .none => γ ∉ Φ
    | .single => γ ∈ Φ ∧ P.root α + γ ∉ Φ ∧ P.root β + γ ∉ Φ
    | .double => γ ∈ Φ ∧ P.root α + γ ∈ Φ ∧ P.root β + γ ∉ Φ ∧ P.root α + (P.root α + γ) ∉ Φ
    | .reverseDouble =>
      γ ∈ Φ ∧ P.root α + γ ∉ Φ ∧ P.root β + γ ∈ Φ ∧ P.root β + (P.root β + γ) ∉ Φ
    | .shortPair => γ ∈ Φ ∧ P.root α + γ ∈ Φ ∧ P.root β + γ ∈ Φ
    | .triple => γ ∈ Φ ∧ P.root α + γ ∈ Φ ∧ P.root β + γ ∉ Φ ∧ P.root α + (P.root α + γ) ∈ Φ
    | .reverseTriple =>
      γ ∈ Φ ∧ P.root α + γ ∉ Φ ∧ P.root β + γ ∈ Φ ∧ P.root β + (P.root β + γ) ∈ Φ := by
  cases s
  case none => exact h
  case single =>
    obtain ⟨γ, hγ, hα, hβ⟩ := h
    simp only [← hγ]
    exact ⟨⟨γ, rfl⟩, hα, hβ⟩
  case double =>
    obtain ⟨γ, δ, hγ, hδ, hβ, hα⟩ := h
    simp only [← hγ, ← hδ]
    exact ⟨⟨γ, rfl⟩, ⟨δ, rfl⟩, hβ, hα⟩
  case reverseDouble =>
    obtain ⟨γ, δ, hγ, hδ, hα, hβ⟩ := h
    simp only [← hγ, ← hδ]
    exact ⟨⟨γ, rfl⟩, hα, ⟨δ, rfl⟩, hβ⟩
  case shortPair =>
    obtain ⟨γ, δ, ε, hγ, hδ, hε⟩ := h
    simp only [← hγ, ← hδ]
    exact ⟨⟨γ, rfl⟩, ⟨δ, rfl⟩, ⟨ε, hε.trans (add_comm _ _)⟩⟩
  case triple =>
    obtain ⟨γ, δ, ε, hγ, hδ, hε⟩ := h
    simp only [← hγ, ← hδ]
    exact ⟨⟨γ, rfl⟩, ⟨δ, rfl⟩, P.root_add_root_notMem_of_triple hγ hδ hε, ⟨ε, hε⟩⟩
  case reverseTriple =>
    obtain ⟨γ, δ, ε, hγ, hδ, hε⟩ := h
    simp only [← hγ, ← hδ]
    exact ⟨⟨γ, rfl⟩, P.root_add_root_notMem_of_triple (hγ.trans (add_comm _ _)) hδ hε,
      ⟨δ, rfl⟩, ⟨ε, hε⟩⟩

variable (α β) in
/-- **Exactly one of the seven cases holds** for two roots `α` and `β` of a finite
crystallographic root pairing. -/
theorem existsUnique_isRootSumCase : ∃! s, P.IsRootSumCase α β s := by
  obtain ⟨s, hs⟩ := P.exists_isRootSumCase α β
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  have hs := hs.sums
  have ht := ht.sums
  cases s <;> cases t <;> first | rfl | (simp only at hs ht; tauto)

end RootPairing
