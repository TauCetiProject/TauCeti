/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.RegularTree
public import TauCeti.Combinatorics.SimpleGraph.TreeWalkCount

/-!
# Closed walks at the root of the regular tree

The tree numbers `TauCeti.treeWalkCount k ℓ 0` are defined by a recursion on the height of a walk
in a rooted `k`-regular tree, without constructing the tree. This file identifies them with the
number of closed walks of length `ℓ` at the root of the actual tree `TauCeti.regularTree k`. These
numbers are the moments of the Kesten–McKay law, and they are the closed-walk counts that the
spectra of large regular graphs of large girth are compared against.

## Main results

* `TauCeti.card_walk_regularTreeRoot`: the closed walks of length `ℓ` at the root of
  `regularTree k` number `treeWalkCount k ℓ 0`.

The same count holds at every vertex of the tree, and of every locally finite acyclic `k`-regular
graph, by `SimpleGraph.IsAcyclic.card_walk_eq_treeWalkCount`.

## References

* B. D. McKay, *The expected eigenvalue distribution of a large regular graph*, Linear Algebra
  and its Applications 40 (1981), 203–216, Lemma 2.1.
-/

public section

open SimpleGraph

namespace TauCeti

/-- **Closed walks in the regular tree.** The closed walks of length `ℓ` at the root of the
`k`-regular tree `regularTree k` number `treeWalkCount k ℓ 0`, the moments of the Kesten–McKay
law. -/
theorem card_walk_regularTreeRoot (k ℓ : ℕ) :
    Nat.card {w : (regularTree k).Walk (regularTreeRoot k) (regularTreeRoot k) //
      w.length = ℓ} = treeWalkCount k ℓ 0 := by
  rw [Nat.card_eq_fintype_card]
  exact (isTree_regularTree k).isAcyclic.card_walk_eq_treeWalkCount
    (isRegularOfDegree_regularTree k) _ ℓ

end TauCeti
