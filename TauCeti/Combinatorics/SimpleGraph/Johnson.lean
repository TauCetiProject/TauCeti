/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card

/-!
# Johnson graphs

The Johnson graph `TauCeti.johnsonGraph α k`, written `J(|α|, k)`, has the `k`-element subsets
of `α` as vertices, two of them adjacent when they are distinct and meet in `k - 1` points; it is
the graph of the Johnson association scheme at distance one. Its vertex type is that of the Kneser
graph `TauCeti.kneserGraph α k`. The triangular graph `T(m)` is `J(m, 2)`: two distinct
`2`-subsets are adjacent when they share a point.

## Main definitions

* `TauCeti.johnsonGraph α k`: the Johnson graph of the `k`-element subsets of `α`.

## Main results

* `TauCeti.johnsonGraph_adj`: adjacency in the Johnson graph.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 12.4.2, p. 179.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α] {k : ℕ}

variable (α k) in
/-- The Johnson graph `J(|α|, k)`: the `k`-element subsets of `α`, two of them adjacent when they
are distinct and meet in `k - 1` points. -/
def johnsonGraph : SimpleGraph {s : Finset α | s.card = k} where
  Adj s t := s ≠ t ∧ #((s : Finset α) ∩ t) + 1 = k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two `k`-subsets are adjacent in `J(|α|, k)` when they are distinct and meet in `k - 1`
points. -/
@[simp, grind =]
theorem johnsonGraph_adj {s t : {s : Finset α | s.card = k}} :
    (johnsonGraph α k).Adj s t ↔ s ≠ t ∧ #((s : Finset α) ∩ t) + 1 = k :=
  Iff.rfl

/-- Adjacency in the Johnson graph is decidable when equality on `α` is. -/
instance (k : ℕ) : DecidableRel (johnsonGraph α k).Adj :=
  fun _ _ ↦ decidable_of_iff' _ johnsonGraph_adj

end TauCeti
