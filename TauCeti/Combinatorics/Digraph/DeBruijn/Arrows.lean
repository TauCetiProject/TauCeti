/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.DeBruijn.Basic
public import TauCeti.Combinatorics.Network.Degree

/-!
# The arrow family of a de Bruijn graph

The vertices are length-`n` words, and an arrow remembers the letter appended to its source.
Thus even the empty register has one distinct loop per letter. The arrows, with both endpoints,
are in bijection with length-`n + 1` words: the source is the initial segment and the target is
the final segment. This identifies the graph used by Eulerian-circuit enumeration with its
adjacency matrix, including the parallel loops when `n = 0`.

Reference: R. P. Stanley, *Topics in Algebraic Combinatorics*, draft of 1 February 2013,
Example 10.8, pp. 195–197.
-/

public section

namespace TauCeti.DeBruijn

variable {α : Type*} {n : ℕ}

/-- An arrow is a letter whose shift takes the source register to the target register. -/
abbrev Hom (u v : Fin n → α) := {a : α // step u a = v}

/-- Arrows with their endpoints correspond to words one letter longer than a vertex.
The word is the source followed by the appended letter. -/
def arrowEquivWord : (Σ u v : Fin n → α, Hom u v) ≃ (Fin (n + 1) → α) :=
  ((Equiv.sigmaEquivProdOfEquiv fun u ↦ Equiv.sigmaFiberEquiv (step u)).trans
    (Equiv.prodComm _ _)).trans (Fin.snocEquiv fun _ ↦ α)

/-- The word associated to an arrow consists of its source and its input letter. -/
@[simp] theorem arrowEquivWord_apply (e : Σ u v : Fin n → α, Hom u v) :
    arrowEquivWord e = Fin.snoc e.1 e.2.2.val := (rfl)

/-- Recovering the arrow of a word takes its initial and final length-`n` segments. -/
@[simp] theorem arrowEquivWord_symm_apply (w : Fin (n + 1) → α) :
    arrowEquivWord.symm w =
      ⟨Fin.init w, Fin.tail w, ⟨w (Fin.last n), by rw [step_def, Fin.snoc_init_self]⟩⟩ := by
  apply arrowEquivWord.injective
  simp

/-- The target of an arrow is the final segment of its associated word. -/
theorem tail_arrowEquivWord (e : Σ u v : Fin n → α, Hom u v) :
    Fin.tail (arrowEquivWord e) = e.2.1 := by
  rw [arrowEquivWord_apply, ← step_def]
  exact e.2.2.property

section Finite

variable [Fintype α] [DecidableEq α]

/-- The arrow family realizes the de Bruijn adjacency matrix, with multiplicity. -/
@[simp] theorem card_hom (u v : Fin n → α) :
    Fintype.card (Hom u v) = adjacency n u v := by
  simp [adjacency_apply, Fintype.card_subtype]

/-- Every vertex has one outgoing arrow for each letter. -/
@[simp] theorem outDegree_hom (u : Fin n → α) :
    outDegree (Hom (α := α) (n := n)) u = Fintype.card α := by
  simp [outDegree_eq_sum]

/-- Every vertex has as many incoming arrows as there are letters, so the graph is balanced. For
`n > 0` all of them append the same letter, the last letter of the vertex, and there is one for each
possible first letter of the source; for `n = 0` they are the loops at the empty word, one for each
appended letter. -/
@[simp] theorem inDegree_hom (u : Fin n → α) :
    inDegree (Hom (α := α) (n := n)) u = Fintype.card α := by
  simp [inDegree_eq_sum]

end Finite

end TauCeti.DeBruijn
