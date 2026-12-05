/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Defs

/-!
# Hamming graphs and the hypercube

The Hamming graph `H(d, |Q|)` has as vertices the words `Fin d → Q` of length `d` over an
alphabet `Q`, two words being adjacent when they differ in exactly one coordinate. The hypercube
`Q_d` is `H(d, 2)`, on the words over `Bool`.

## Main definitions

* `SimpleGraph.hammingGraph d Q`: the Hamming graph `H(d, |Q|)`.
* `SimpleGraph.hypercube d`: the hypercube `Q_d = H(d, 2)`.
* `SimpleGraph.hammingGraphSuccIso d Q`: the isomorphism `H(d + 1, q) ≃g H(d, q) □ K_q` splitting
  off the first coordinate.

## Main results

* `SimpleGraph.hammingGraph_isRegularOfDegree`: `H(d, q)` is regular of degree `d (q - 1)`.
* `SimpleGraph.hammingGraph_connected`: `H(d, q)` is connected for a nonempty alphabet.
* `SimpleGraph.hammingGraph_dist`: the graph distance of `H(d, q)` is the Hamming distance.
* `SimpleGraph.nonempty_iso_hammingGraph_succ`: `H(d + 1, q) ≅ H(d, q) □ K_q`.
* `SimpleGraph.hypercube_isBipartite`: the hypercube is bipartite.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer (2012), §12.4.1, p. 178.

The definitions, statements and proofs are adapted from lean-ASGT,
<https://github.com/bjbraams/lean-ASGT>, files `ASGT/GraphSpectra/Basic.lean` (`hammingGraph`,
`hypercube`) and `ASGT/GraphSpectra/Families.lean` (`hammingGraph_isRegularOfDegree`,
`hammingGraphSuccIso`, `hammingGraph_connected`, `hammingGraph_dist`, `hypercube_isBipartite`).
-/

public section

open Finset

namespace SimpleGraph

/-- The **Hamming graph** `H(d, |Q|)`: the words of length `d` over `Q`, adjacent when they differ
in exactly one coordinate. -/
def hammingGraph (d : ℕ) (Q : Type*) [DecidableEq Q] : SimpleGraph (Fin d → Q) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h ↦ by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- The `d`-dimensional **hypercube** `Q_d = H(d, 2)`, on the words of length `d` over `Bool`. -/
abbrev hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) := hammingGraph d Bool

variable {d : ℕ} {Q : Type*} [DecidableEq Q]

/-- Two words are adjacent in the Hamming graph when their Hamming distance is `1`. -/
@[simp]
theorem hammingGraph_adj {x y : Fin d → Q} : (hammingGraph d Q).Adj x y ↔ hammingDist x y = 1 :=
  Iff.rfl

instance : DecidableRel (hammingGraph d Q).Adj :=
  fun _ _ ↦ decidable_of_iff _ hammingGraph_adj.symm

/-- The isomorphism `H(d + 1, q) ≃g H(d, q) □ K_q` that splits off the first coordinate. -/
def hammingGraphSuccIso (d : ℕ) (Q : Type*) [DecidableEq Q] :
    hammingGraph (d + 1) Q ≃g hammingGraph d Q □ (⊤ : SimpleGraph Q) where
  toEquiv := (Fin.consEquiv fun _ ↦ Q).symm.trans (Equiv.prodComm _ _)
  map_rel_iff' {x y} := by
    -- `Fin.consEquiv` splits a word into its first letter and its tail.
    have hz (z : Fin (d + 1) → Q) :
        ((Fin.consEquiv fun _ ↦ Q).symm z).swap = (Fin.tail z, z 0) := rfl
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, hz, boxProd_adj, hammingGraph_adj,
      top_adj, TauCeti.hammingDist_eq_hammingDist_tail_add]
    by_cases h : x 0 = y 0 <;> simp [h]

/-- The isomorphism `H(d + 1, q) ≃g H(d, q) □ K_q` sends a word to its tail and its first
letter. -/
@[simp]
theorem hammingGraphSuccIso_apply (d : ℕ) (Q : Type*) [DecidableEq Q] (x : Fin (d + 1) → Q) :
    hammingGraphSuccIso d Q x = (Fin.tail x, x 0) := (rfl)

/-- The inverse successor isomorphism prepends the second component to the first component. -/
@[simp]
theorem hammingGraphSuccIso_symm_apply (d : ℕ) (Q : Type*) [DecidableEq Q]
    (p : (Fin d → Q) × Q) :
    (hammingGraphSuccIso d Q).symm p = Fin.cons p.2 p.1 := (rfl)

/-- **`H(d + 1, q) ≅ H(d, q) □ K_q`.** -/
theorem nonempty_iso_hammingGraph_succ (d : ℕ) (Q : Type*) [DecidableEq Q] :
    Nonempty (hammingGraph (d + 1) Q ≃g hammingGraph d Q □ (⊤ : SimpleGraph Q)) :=
  ⟨hammingGraphSuccIso d Q⟩

/-- **`H(d, q)` is regular of degree `d (q - 1)`.** The neighbours of a word change one of its `d`
letters to one of the `q - 1` other letters. -/
theorem hammingGraph_isRegularOfDegree (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q] :
    (hammingGraph d Q).IsRegularOfDegree (d * (Fintype.card Q - 1)) := by
  intro x
  have hcard : Fintype.card (Σ i : Fin d, {a : Q // a ≠ x i}) = d * (Fintype.card Q - 1) := by
    simp [Fintype.card_sigma, Fintype.card_subtype_compl]
  rw [← card_neighborFinset_eq_degree, ← hcard, ← card_univ]
  symm
  refine card_bij (fun p _ ↦ Function.update x p.1 p.2) (fun p _ ↦ ?_)
    (fun p _ q _ h ↦ ?_) (fun y hy ↦ ?_)
  · rw [mem_neighborFinset, hammingGraph_adj]
    exact le_antisymm (TauCeti.hammingDist_update_le_one x p.1 p.2) (hammingDist_pos.2
      fun h ↦ p.2.property (by simpa using (congrFun h p.1).symm))
  · obtain ⟨i, a, ha⟩ := p
    obtain ⟨j, b, hb⟩ := q
    obtain rfl : i = j := by
      by_contra hij
      have hi := congrFun h i
      rw [Function.update_self, Function.update_of_ne hij] at hi
      exact ha hi
    obtain rfl : a = b := by simpa using congrFun h i
    rfl
  · rw [mem_neighborFinset, hammingGraph_adj, hammingDist, card_eq_one] at hy
    obtain ⟨i, hi⟩ := hy
    have hmem (j : Fin d) : x j ≠ y j ↔ j = i := by
      simpa using Finset.ext_iff.1 hi j
    refine ⟨⟨i, y i, ((hmem i).2 rfl).symm⟩, mem_univ _, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact not_not.1 fun hne ↦ hj ((hmem j).1 hne)

/-- **`H(d, q)` is connected** for a nonempty alphabet. -/
theorem hammingGraph_connected (d : ℕ) (Q : Type*) [Nonempty Q] [DecidableEq Q] :
    (hammingGraph d Q).Connected := by
  induction d with
  | zero => exact ⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩
  | succ d ih => exact (hammingGraphSuccIso d Q).connected_iff.2 (ih.boxProd connected_top)

/-- The extended graph distance of `H(d, q)` is the Hamming distance. -/
theorem hammingGraph_edist (x y : Fin d → Q) :
    (hammingGraph d Q).edist x y = hammingDist x y := by
  induction d with
  | zero => simp [Subsingleton.elim x y]
  | succ d ih =>
    rw [← (hammingGraphSuccIso d Q).edist_eq x y, hammingGraphSuccIso_apply,
      hammingGraphSuccIso_apply, edist_boxProd, ih, edist_top,
      TauCeti.hammingDist_eq_hammingDist_tail_add]
    by_cases h : x 0 = y 0 <;> simp [h]

/-- **The graph distance of `H(d, q)` is the Hamming distance.** -/
theorem hammingGraph_dist (x y : Fin d → Q) :
    (hammingGraph d Q).dist x y = hammingDist x y := by
  rw [SimpleGraph.dist, hammingGraph_edist, ENat.toNat_natCast]

/-- **The hypercube is bipartite**: colour a word by the parity of its number of letters `true`. -/
theorem hypercube_isBipartite (d : ℕ) : (hypercube d).IsBipartite := by
  let f : (Fin d → Bool) → ZMod 2 := fun x ↦ ∑ i, if x i then 1 else 0
  -- The colours of two words add up to their Hamming distance modulo `2`.
  have key (x y : Fin d → Bool) : f x + f y = hammingDist x y := by
    simp only [f, hammingDist, card_filter, ← sum_add_distrib]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> decide
  have hc : (hypercube d).Coloring (ZMod 2) := Coloring.mk f fun {x y} h hxy ↦ by
    have hk := key x y
    rw [hxy, CharTwo.add_self_eq_zero, hammingGraph_adj.1 h] at hk
    exact absurd hk (by decide)
  simpa using hc.colorable

end SimpleGraph
