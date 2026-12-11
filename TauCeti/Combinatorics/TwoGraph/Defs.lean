/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Card

/-!
# Two-graphs

`Finset.IsTwoGraph` characterizes finite families of triples by a parity condition on
four-element sets, without reference to a graph.
-/

public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A two-graph is a collection of three-element vertex sets in which every four-element set
contains an even number of members (Brouwer–Haemers, *Spectra of Graphs*, §10.2). -/
structure IsTwoGraph (Δ : Finset (Finset V)) : Prop where
  /-- Every member of `Δ` is a triple. -/
  card_eq_three {t : Finset V} (ht : t ∈ Δ) : #t = 3
  /-- Every four-element set `s` contains an even number of members of `Δ`. -/
  even_card_filter_subset {s : Finset V} (hs : #s = 4) : Even #(Δ.filter (· ⊆ s))

end Finset
