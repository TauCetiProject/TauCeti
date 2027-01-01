/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.HaltingTree.Basic
public import TauCeti.Computability.TreeCode

/-!
# Tree codes of halting trees

The halting tree `TauCeti.Oracle.Single.Code.haltingTree c n` is a computable tree, uniformly in the
oracle program `c` and the input `n`: there is a primitive recursive function assigning to `(c, n)`
a tree code of it in the sense of `Nat.IsTreeCode`.

## Main results

* `TauCeti.Oracle.Single.Code.exists_primrec₂_isTreeCode_haltingTree`: primitive recursive tree
  codes of the halting trees.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

namespace TauCeti.Oracle.Single.Code

/-- The halting trees have tree codes which are primitive recursive in the program and the
input. -/
theorem exists_primrec₂_isTreeCode_haltingTree :
    ∃ t : Code → ℕ → ℕ, _root_.Primrec₂ t ∧
      ∀ c n, (t c n).IsTreeCode ∧ (t c n).treeOf = haltingTree c n := by
  obtain ⟨t, ht, h⟩ := Nat.exists_primrec_isTreeCode_of_computablePred
    (T := fun p : Code × ℕ => haltingTree p.1 p.2) (fun _ => mem_haltingTree.2 (evaln_zero _ _))
    computablePred_mem_haltingTree
  exact ⟨fun c n => t (c, n), ht, fun c n => h (c, n)⟩

end TauCeti.Oracle.Single.Code
