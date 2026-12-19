/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.BFTree

/-!
# Examples of the forced back-and-forth tree

These examples exercise the forced back-and-forth tree on `ℕ`, along the identity enumeration,
through public statements only.

* For a unary predicate `P` in a language without nullary symbols, the codes of `P = {0}` and of
  `P = ∅` have the tree of the root alone: no answer to the first left query `0` has its atomic
  type. That tree is well-founded of rank `1`.
* A code and its image under the transposition of `0` and `1` (for instance the codes of `P = {0}`
  and `P = {1}`) are isomorphic, so their forced tree has a branch.
* Two codes disagreeing on a nullary relation symbol `Q` have the empty tree: the empty tuples
  already differ in atomic type.
-/

public section

open Descriptive Descriptive.Tree FirstOrder FirstOrder.Language TauCeti RelationalConfiguration

namespace TauCeti.RelationalConfiguration.BFTreeExamples

variable {L : Language} [L.IsRelational]

/-- The forced tree of `P = {0}` against `P = ∅` contains no list of length one, because the first
left query `0` satisfies `P` and no right answer does. -/
theorem singleton_notMem_bfTree {R : L.Relations 1}
    {c d : RelationalConfiguration L ℕ} (hc : c.eval (atom R ![0]) = true)
    (hd : ∀ v, d.eval (atom R ![v]) = false) (p : ℕ × ℕ) : [p] ∉ bfTree id c d := by
  intro hp
  obtain ⟨hsched, htype⟩ := mem_bfTree.1 hp
  have h0 : p.1 = 0 := by simpa using hsched 0
  have hR := @SameAtomicType.rel_iff L 1 ℕ ℕ c.toStructure d.toStructure _ _ _ htype 1 R id
  have hx : (fun i : Fin [p].length => ([p][i]).1) ∘ id = ![0] := by
    funext i
    fin_cases i
    simp [h0]
  have hy : (fun i : Fin [p].length => ([p][i]).2) ∘ id = ![p.2] := by
    funext i
    fin_cases i
    simp
  rw [hx, hy, toStructure_relMap, toStructure_relMap, hc, hd] at hR
  simp at hR

-- The codes of `P = {0}` and `P = ∅` have the tree of the root alone.
example [IsEmpty (L.Relations 0)] {R : L.Relations 1} {c d : RelationalConfiguration L ℕ}
    (hc : c.eval (atom R ![0]) = true) (hd : ∀ v, d.eval (atom R ![v]) = false)
    (w : List (ℕ × ℕ)) : w ∈ bfTree id c d ↔ w = [] := by
  refine ⟨fun hw => ?_, fun hw => hw ▸ nil_mem_bfTree⟩
  rcases w with _ | ⟨p, w⟩
  · rfl
  · exact (singleton_notMem_bfTree hc hd p (mem_of_prefix ⟨w, rfl⟩ hw)).elim

-- That tree is well-founded of rank `1`.
example [IsEmpty (L.Relations 0)] {R : L.Relations 1} {c d : RelationalConfiguration L ℕ}
    (hc : c.eval (atom R ![0]) = true) (hd : ∀ v, d.eval (atom R ![v]) = false) :
    IsWellFounded (bfTree id c d) ∧ rank (bfTree id c d) = 1 := by
  have hwf : IsWellFounded (bfTree id c d) := by
    refine isWellFounded_iff_body_eq_empty.2 (Set.eq_empty_of_forall_notMem fun x hx => ?_)
    exact singleton_notMem_bfTree hc hd (x 0) (by simpa [initialSegment_def] using mem_body.1 hx 1)
  have hsub (p : ℕ × ℕ) : subAt (bfTree id c d) [p] = ⊥ :=
    tree_eq_bot.2 (by simpa using singleton_notMem_bfTree hc hd p)
  refine ⟨hwf, ?_⟩
  simp [hwf.rank_eq_succ_iSup nil_mem_bfTree, hsub]

-- A code and its image under the transposition of `0` and `1` are isomorphic, so their forced
-- tree has a branch; for the code of `P = {0}` the image is the code of `P = {1}`.
example (c : RelationalConfiguration L ℕ) :
    (body (bfTree id c (Equiv.swap 0 1 • c))).Nonempty :=
  (body_bfTree_nonempty_iff Function.surjective_id).2 (isoSetoid_perm_smul _ c)

-- Two codes disagreeing on a nullary relation symbol have the empty forced tree.
example {Q : L.Relations 0} {c d : RelationalConfiguration L ℕ}
    (h : c.eval (atom Q Fin.elim0) ≠ d.eval (atom Q Fin.elim0)) : bfTree id c d = ⊥ :=
  bfTree_eq_bot_of_eval_ne h

end TauCeti.RelationalConfiguration.BFTreeExamples
