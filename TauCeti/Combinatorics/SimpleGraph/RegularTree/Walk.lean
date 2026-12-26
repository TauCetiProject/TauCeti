/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.RegularTree
public import TauCeti.Combinatorics.SimpleGraph.TreeWalkCount

/-!
# Closed walks in the regular tree

The closed walks of length `ℓ` at the root of the `k`-regular tree number `treeWalkCount k ℓ 0`
(`TauCeti.card_walk_regularTreeRoot`): the tree is acyclic and `k`-regular, so this is the case of
`SimpleGraph.IsAcyclic.card_walk_eq_treeWalkCount`. For `k = 3` these numbers are
`1, 0, 3, 0, 15, 0, 87, 0, 543` for `ℓ = 0, …, 8`.

## Main results

* `TauCeti.card_walk_regularTreeRoot`: the number of closed walks of length `ℓ` at the root of
  `TauCeti.regularTree k` is `TauCeti.treeWalkCount k ℓ 0`.

## References

* S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*, Bull. AMS 43 (2006),
  §5.2.2, pp. 484–485.
-/

public section

namespace TauCeti

/-- **Closed walks at the root of the regular tree.** The closed walks of length `ℓ` at the root
of the `k`-regular tree number `treeWalkCount k ℓ 0`. -/
theorem card_walk_regularTreeRoot (k ℓ : ℕ) :
    Nat.card {w : (regularTree k).Walk (regularTreeRoot k) (regularTreeRoot k) //
      w.length = ℓ} = treeWalkCount k ℓ 0 := by
  classical
  have h := (isTree_regularTree k).isAcyclic.card_walk_eq_treeWalkCount
    (isRegularOfDegree_regularTree k) (regularTreeRoot k) ℓ
  -- Main counts the walks as a set; here they form a subtype.
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_ofPred_eq.to_iff.symm)).trans
    (Nat.card_eq_fintype_card.trans h)

end TauCeti
