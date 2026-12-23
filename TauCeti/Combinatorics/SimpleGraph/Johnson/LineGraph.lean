/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Johnson.Basic

/-!
# The triangular graph is the line graph of the complete graph

The triangular graph `J(|α|, 2)` is isomorphic to the line graph of the complete graph on `α`. An
edge `s(a, b)` of `⊤` corresponds to the `2`-subset `{a, b}` of `α`. Two distinct edges share an
endpoint exactly when the corresponding `2`-subsets meet, which is adjacency in `J(|α|, 2)`.

## Main definitions

* `TauCeti.lineGraphTopIsoJohnsonGraph α`: the line graph of the complete graph on `α` is
  isomorphic to `J(|α|, 2)`, via `SimpleGraph.topEdgeSetEquivFinsetCardTwo`.

## Main results

* `TauCeti.coe_lineGraphTopIsoJohnsonGraph_apply`, `TauCeti.lineGraphTopIsoJohnsonGraph_apply_mk`:
  the isomorphism sends the edge `s(a, b)` to the `2`-subset `{a, b}`.
* `TauCeti.nonempty_iso_johnsonGraph_two_lineGraph`: `J(|α|, 2)` is isomorphic to the line graph
  of the complete graph on `α`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 1.4.5, p. 10, and Section 12.4.2, p. 179.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*} [DecidableEq α]

variable (α)

/-- The line graph of the complete graph on `α` is isomorphic to the triangular graph
`J(|α|, 2)`, sending the edge `s(a, b)` to the `2`-subset `{a, b}`. -/
noncomputable def lineGraphTopIsoJohnsonGraph :
    (⊤ : _root_.SimpleGraph α).lineGraph ≃g johnsonGraph α 2 where
  toEquiv := _root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo α
  map_rel_iff' {e f} := by
    have key (g : (⊤ : _root_.SimpleGraph α).edgeSet) :
        ((_root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo α g : {s : Finset α | s.card = 2}) :
          Finset α) = (g : Sym2 α).toFinset :=
      _root_.SimpleGraph.coe_topEdgeSetEquivFinsetCardTwo_apply g
    rw [johnsonGraph_two_adj, _root_.SimpleGraph.lineGraph_adj_iff_exists,
      (_root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo α).injective.ne_iff]
    simp [Finset.Nonempty, key]

@[simp]
theorem coe_lineGraphTopIsoJohnsonGraph_apply (e : (⊤ : _root_.SimpleGraph α).edgeSet) :
    ((lineGraphTopIsoJohnsonGraph α e : {s : Finset α | s.card = 2}) : Finset α) =
      (e : Sym2 α).toFinset :=
  _root_.SimpleGraph.coe_topEdgeSetEquivFinsetCardTwo_apply e

@[simp]
theorem lineGraphTopIsoJohnsonGraph_apply_mk {x y : α} (hxy : x ≠ y) :
    lineGraphTopIsoJohnsonGraph α ⟨s(x, y), hxy⟩ = ⟨{x, y}, card_pair hxy⟩ :=
  _root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo_apply_mk hxy

@[simp]
theorem lineGraphTopIsoJohnsonGraph_symm_apply_pair {x y : α} (hxy : x ≠ y) :
    (lineGraphTopIsoJohnsonGraph α).symm ⟨{x, y}, card_pair hxy⟩ = ⟨s(x, y), hxy⟩ :=
  _root_.SimpleGraph.topEdgeSetEquivFinsetCardTwo_symm_apply_pair hxy

/-- `J(|α|, 2)` is isomorphic to the line graph of the complete graph on `α`; for `α = Fin n`
this is `J(n, 2) ≅ L(Kₙ)`. -/
theorem nonempty_iso_johnsonGraph_two_lineGraph :
    Nonempty (johnsonGraph α 2 ≃g (⊤ : _root_.SimpleGraph α).lineGraph) :=
  ⟨(lineGraphTopIsoJohnsonGraph α).symm⟩

end TauCeti
