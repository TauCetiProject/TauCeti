/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic

/-!
# The Serre graph of a directed multigraph

A directed multigraph with vertices `V` and edges `E` is a pair of maps `src tgt : E → V`, the
two ends of each edge. Loops (`src e = tgt e`) and parallel edges (`src e = src f` and
`tgt e = tgt f` with `e ≠ f`) are allowed. Its Serre graph `SerreGraph.ofEnds src tgt` has the
vertices `V` and the darts `E × Bool`: the dart `(e, false)` runs along `e` from `src e` to
`tgt e`, the dart `(e, true)` runs back, and reversal flips the Boolean. A loop thus gives two
distinct darts with the same ends, as Serre's convention requires.

The darts `(e, false)` form an orientation, `SerreGraph.ofEndsPositive src tgt`, and
`SerreGraph.ofEndsPositiveEquiv` identifies it with the edge type `E`. This is how chains on the
edges of a multigraph, such as the dual graph of a nodal curve, are compared with chains on the
chosen darts of a Serre graph.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.1.
-/

public section

namespace TauCeti
namespace SerreGraph

universe u v

variable {V : Type u} {E : Type v}

/-- The Serre graph of the directed multigraph with ends `src tgt : E → V`. The dart `(e, false)`
runs along `e` from `src e` to `tgt e`, and `(e, true)` is its reverse. The definition unfolds
at instance transparency, so that a pair in `E × Bool` is accepted as a dart. -/
@[expose, instance_reducible] def ofEnds (src tgt : E → V) : SerreGraph.{u, v} where
  V := V
  E := E × Bool
  src d := bif d.2 then tgt d.1 else src d.1
  rev d := (d.1, !d.2)
  rev_rev := by simp
  rev_ne := by simp [Prod.ext_iff]

variable (src tgt : E → V)

@[simp] theorem ofEnds_src (d : (ofEnds src tgt).E) :
    (ofEnds src tgt).src d = bif d.2 then tgt d.1 else src d.1 :=
  (rfl)

@[simp] theorem ofEnds_rev (d : (ofEnds src tgt).E) : (ofEnds src tgt).rev d = (d.1, !d.2) :=
  (rfl)

@[simp] theorem ofEnds_tgt (d : (ofEnds src tgt).E) :
    (ofEnds src tgt).tgt d = bif d.2 then src d.1 else tgt d.1 := by
  obtain ⟨e, _ | _⟩ := d <;> rfl

/-- The positive darts `(e, false)`, running along each edge from its source to its target. -/
def ofEndsPositive : Set (ofEnds src tgt).E :=
  {d | d.2 = false}

@[simp] theorem mem_ofEndsPositive_iff (d : (ofEnds src tgt).E) :
    d ∈ ofEndsPositive src tgt ↔ d.2 = false :=
  Iff.rfl

/-- The positive darts form an orientation: exactly one dart of each reversal pair. -/
theorem isOrientation_ofEndsPositive :
    (ofEnds src tgt).IsOrientation (ofEndsPositive src tgt) := by
  rw [isOrientation_iff]
  rintro ⟨e, _ | _⟩ <;> simp

/-- The edges of a multigraph correspond to the positive darts of its Serre graph. -/
def ofEndsPositiveEquiv : E ≃ ofEndsPositive src tgt where
  toFun e := ⟨(e, false), rfl⟩
  invFun d := d.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨e, b⟩, hb⟩
    simp only [mem_ofEndsPositive_iff] at hb
    subst hb
    rfl

@[simp] theorem ofEndsPositiveEquiv_apply_coe (e : E) :
    (ofEndsPositiveEquiv src tgt e : (ofEnds src tgt).E) = (e, false) :=
  (rfl)

@[simp] theorem ofEndsPositiveEquiv_symm_apply (d : ofEndsPositive src tgt) :
    (ofEndsPositiveEquiv src tgt).symm d = d.val.1 :=
  (rfl)

end SerreGraph
end TauCeti
