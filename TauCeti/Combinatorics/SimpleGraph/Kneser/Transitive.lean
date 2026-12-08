/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import Mathlib.Logic.Equiv.Fintype

/-!
# Kneser graphs are vertex-transitive

An equivalence `e : α ≃ β` of ground types carries the `k`-subsets of `α` to the `k`-subsets of
`β` and keeps disjointness, so it induces an isomorphism of the Kneser graphs
`KG(α, k) ≃g KG(β, k)`. In this way the permutations of `α` act on `KG(α, k)` by automorphisms.
Any two `k`-subsets of `α` are carried to each other by a permutation of `α`, so this action is
transitive on the vertices: every Kneser graph is vertex-transitive, with no condition on `α`
(which may be infinite) or on `k`. In particular the Petersen graph `KG(5, 2)` is
vertex-transitive.

## Main results

* `TauCeti.isVertexTransitive_kneserGraph`: every Kneser graph is vertex-transitive.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Sections 1.6 and 3.1.

The proof of vertex-transitivity is adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/GraphSymmetryAndCayleyGraphs/Automorphisms.lean`.
-/

public section

open SimpleGraph

namespace TauCeti

/-- **Kneser graphs are vertex-transitive**: the permutations of the ground type `α`, acting
through `kneserGraphIsoOfEquiv`, are transitive on the `k`-subsets of `α`, for every type `α` and
every `k`. -/
theorem isVertexTransitive_kneserGraph (α : Type*) (k : ℕ) :
    (kneserGraph α k).IsVertexTransitive := by
  classical
  refine isVertexTransitive_iff.2 fun A B ↦ ?_
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (A : Finset α) (B : Finset α)
    (A.property.trans B.property.symm)
  exact ⟨kneserGraphIsoOfEquiv k σ,
    Subtype.ext ((val_kneserGraphIsoOfEquiv_apply k σ A).trans hσ)⟩

end TauCeti
