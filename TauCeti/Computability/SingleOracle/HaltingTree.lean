/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Halting trees of oracle programs

This file defines the canonical halting tree `TauCeti.Oracle.Single.Code.haltingTree c n` of an
oracle program `c` on input `n`: the descriptive tree on `ℕ` consisting of finite oracle strings
`l` against which `c` fails to halt within fuel `l.length`.

## Main definitions

* `TauCeti.Oracle.Single.Code.haltingTree`: finite sequences `l` on which `c` does not halt
  within fuel `l.length` against `fun z => l[z]?`.

## Main results

* `TauCeti.Oracle.Single.Code.mem_haltingTree`: membership characterization of `haltingTree`.
* `TauCeti.Oracle.Single.Code.primrecPred_mem_haltingTree`: uniform primitive recursiveness of
  membership in `(c, n, l)`.
* `TauCeti.Oracle.Single.Code.computablePred_mem_haltingTree`: uniform computability of
  membership in `(c, n, l)`.
* `TauCeti.Oracle.Single.Code.mem_body_haltingTree_iff`: `x` lies in the body of
  `haltingTree c n` iff `Code.eval (x : ℕ →. ℕ) c n` diverges.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd edition, AMS, 2009, Chapter 3C.
-/

public section

namespace TauCeti.Oracle.Single.Code

/-- The **halting tree** of an oracle program `c` on input `n`: the finite oracle strings `l`
against which `c` fails to halt on `n` within fuel `l.length`. -/
def haltingTree (c : Code) (n : ℕ) : Descriptive.tree ℕ :=
  ⟨{l | evaln (fun z => l[z]?) l.length c n = none},
    fun _ _ => evaln_eq_none_of_prefix (List.prefix_append _ _)⟩

/-- Membership in `haltingTree c n`. -/
@[simp]
theorem mem_haltingTree {c : Code} {n : ℕ} {l : List ℕ} :
    l ∈ haltingTree c n ↔ evaln (fun z => l[z]?) l.length c n = none :=
  Iff.rfl

/-- Membership in `haltingTree` is uniformly primitive recursive in `(c, n, l)`. -/
theorem primrecPred_mem_haltingTree :
    PrimrecPred (fun p : (Code × ℕ) × List ℕ => p.2 ∈ haltingTree p.1.1 p.1.2) := by
  have hprim : Primrec fun p : (Code × ℕ) × List ℕ =>
      !(evaln (fun z => p.2[z]?) p.2.length p.1.1 p.1.2).isSome :=
    Primrec.not.comp <| Primrec.option_isSome.comp <| primrec_evaln_list.comp <|
      Primrec.snd.pair <| (Primrec.list_length.comp Primrec.snd).pair <|
        (Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst)
  exact (Primrec.primrecPred (p := fun p : (Code × ℕ) × List ℕ =>
      evaln (fun z => p.2[z]?) p.2.length p.1.1 p.1.2 = none)
    (hprim.of_eq fun p => by
      cases evaln (fun z => p.2[z]?) p.2.length p.1.1 p.1.2 <;> simp)).of_eq fun _ =>
    mem_haltingTree.symm

/-- Membership in `haltingTree` is uniformly computable in `(c, n, l)`. -/
theorem computablePred_mem_haltingTree :
    ComputablePred (fun p : (Code × ℕ) × List ℕ => p.2 ∈ haltingTree p.1.1 p.1.2) :=
  primrecPred_mem_haltingTree.computablePred

/-- The body of `haltingTree c n` is the non-halting set of `c` on input `n`. -/
@[simp high]
theorem mem_body_haltingTree_iff {c : Code} {n : ℕ} {x : ℕ → ℕ} :
    x ∈ Descriptive.Tree.body (haltingTree c n) ↔ ¬ (eval (x : ℕ →. ℕ) c n).Dom := by
  rw [Descriptive.Tree.mem_body, dom_eval_iff_exists_evaln_range_map]
  simp [Descriptive.Tree.initialSegment_eq_range_map, Option.isSome_iff_ne_none]

end TauCeti.Oracle.Single.Code
