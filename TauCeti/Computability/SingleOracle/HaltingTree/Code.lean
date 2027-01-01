/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.HaltingTree.Basic
public import TauCeti.Computability.TreeCode
import TauCeti.Computability.Partrec.Code

/-!
# Tree codes of halting trees

The halting tree `TauCeti.Oracle.Single.Code.haltingTree c n` is a computable tree, uniformly in the
oracle program `c` and the input `n`: there is a primitive recursive function assigning to `(c, n)`
a tree code in the sense of `Nat.IsTreeCode`.

## Main definitions

* `TauCeti.Oracle.Single.Code.haltingTreeCode`: a tree code of `haltingTree c n`.

## Main results

* `TauCeti.Oracle.Single.Code.primrec₂_haltingTreeCode`: the code is primitive recursive in
  `(c, n)`.
* `TauCeti.Oracle.Single.Code.isTreeCode_haltingTreeCode`,
  `TauCeti.Oracle.Single.Code.treeOf_haltingTreeCode`: it is a tree code, and the tree it codes is
  the halting tree.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

open Encodable Denumerable

namespace TauCeti.Oracle.Single.Code

private def haltingTreeFn (p : Code × ℕ) : List ℕ →. ℕ := fun l =>
  Part.some (if evaln (fun z => l[z]?) l.length p.1 p.2 = none then 1 else 0)

private theorem partrec₂_haltingTreeFn : Partrec₂ haltingTreeFn := by
  have h : PrimrecPred fun q : (Code × ℕ) × List ℕ =>
      evaln (fun z => q.2[z]?) q.2.length q.1.1 q.1.2 = none :=
    primrecPred_mem_haltingTree.of_eq fun _ => mem_haltingTree
  exact (_root_.Primrec.ite h (_root_.Primrec.const 1) (_root_.Primrec.const 0)).to_comp.partrec

/-- A tree code of the halting tree of the oracle program `c` on input `n`. -/
noncomputable def haltingTreeCode (c : Code) (n : ℕ) : ℕ :=
  encode (partrec₂_haltingTreeFn.specialize (c, n))

/-- `haltingTreeCode` is primitive recursive in the program and the input. -/
theorem primrec₂_haltingTreeCode : _root_.Primrec₂ haltingTreeCode :=
  _root_.Primrec.encode.comp partrec₂_haltingTreeFn.primrec_specialize

/-- The program with index `haltingTreeCode c n` is the characteristic function of
`haltingTree c n`. -/
@[simp, simp↓]
theorem eval_haltingTreeCode (c : Code) (n : ℕ) (l : List ℕ) :
    (ofNat Nat.Partrec.Code (haltingTreeCode c n)).eval (encode l) =
      Part.some (if evaln (fun z => l[z]?) l.length c n = none then 1 else 0) := by
  rw [haltingTreeCode, ofNat_encode, partrec₂_haltingTreeFn.eval_specialize_nat]
  rfl

/-- The set accepted by `haltingTreeCode c n` is the halting tree of `c` on `n`. -/
@[simp]
theorem treeSet_haltingTreeCode (c : Code) (n : ℕ) :
    (haltingTreeCode c n).treeSet = (haltingTree c n : Set (List ℕ)) := by
  ext l
  rw [Nat.mem_treeSet, eval_haltingTreeCode, SetLike.mem_coe, mem_haltingTree]
  split_ifs with h <;> simp [h]

/-- `haltingTreeCode c n` is a tree code. -/
@[simp]
theorem isTreeCode_haltingTreeCode (c : Code) (n : ℕ) : (haltingTreeCode c n).IsTreeCode := by
  have henc : Function.Surjective (encode : List ℕ → ℕ) := (eqv (List ℕ)).surjective
  refine Nat.isTreeCode_iff.2 ⟨henc.forall.2 fun l => ?_, ?_, ?_⟩
  · refine ⟨_, by rw [eval_haltingTreeCode]; exact Part.mem_some _, ?_⟩
    split_ifs <;> decide
  · rw [treeSet_haltingTreeCode, SetLike.mem_coe, mem_haltingTree]
    exact evaln_zero c n
  · rw [treeSet_haltingTreeCode]
    exact (haltingTree c n).property

/-- The tree coded by `haltingTreeCode c n` is the halting tree of `c` on `n`. -/
@[simp]
theorem treeOf_haltingTreeCode (c : Code) (n : ℕ) :
    (haltingTreeCode c n).treeOf = haltingTree c n := by
  ext l
  rw [Nat.mem_treeOf_of_isTreeCode (isTreeCode_haltingTreeCode c n), treeSet_haltingTreeCode,
    SetLike.mem_coe]

end TauCeti.Oracle.Single.Code
