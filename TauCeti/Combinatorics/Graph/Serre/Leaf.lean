/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Degree
public import TauCeti.Combinatorics.Graph.Serre.Dist

/-!
# Leaves of finite trees

A leaf of a Serre graph is a vertex of degree one. In a tree with finitely many vertices, let `S`
be a nonempty set of vertices not containing a vertex `a`. A vertex `w` of `S` farthest from `a`
is reached from `a` by a reduced path ending in a dart `g`, and a dart issuing from `w` other than
the reverse of `g` would extend that path to a longer reduced path, hence leads neither to `a` nor
into `S` (`SerreGraph.IsTree.exists_mem_forall_tgt_notMem`). For `S` the vertices other than `a`,
every vertex `a` other than which there is some vertex is avoided by a leaf
(`SerreGraph.IsTree.exists_ne_and_degree_eq_one`).

Consequently, in a finite tree in which every vertex other than `a` has degree at least two, `a`
is the only vertex (`SerreGraph.IsTree.eq_of_two_le_degree`), and there are no darts. This is the
form in which the stability of the contracted components of a genus-zero nodal curve forces the
curve to be irreducible.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.2, for trees and their paths without backtracking.
-/

public section

namespace TauCeti

namespace SerreGraph

variable {Γ : SerreGraph}

/-- **Farthest vertices of a set in a finite tree.** In a tree with finitely many vertices, let `S`
be a nonempty set of vertices not containing `a`. Then some vertex `w` of `S`, one farthest from
`a`, has a dart `g` such that every other dart issuing from `w` leads neither to `a` nor into `S`:
`g` starts the path back to `a`, and every other dart leads farther from `a`. -/
theorem IsTree.exists_mem_forall_tgt_notMem [Finite Γ.V] (h : Γ.IsTree) {a : Γ.V} {S : Set Γ.V}
    (ha : a ∉ S) (hS : S.Nonempty) :
    ∃ w ∈ S, ∃ g, Γ.src g = w ∧ ∀ e, Γ.src e = w → e ≠ g → Γ.tgt e ≠ a ∧ Γ.tgt e ∉ S := by
  obtain ⟨w, hwS, hmax⟩ := Set.Finite.exists_maximalFor (Γ.dist a) S (Set.toFinite _) hS
  obtain ⟨q, hq, -⟩ := h.existsUnique_isReduced a w
  cases q with
  | nil => exact absurd hwS ha
  | cons q g =>
    refine ⟨_, hwS, Γ.rev g.val, by simp [g.property.2], fun e hes her ↦ ?_⟩
    -- A dart at the end other than the reverse of `g` extends `q.cons g` to a longer reduced path.
    have hlen := h.isAcyclic.dist_tgt_eq_succ hq hes her
    refine ⟨fun hea ↦ ?_, fun heS ↦ ?_⟩
    · rw [hea, (dist_eq_zero_iff ⟨Quiver.Path.nil⟩).2 rfl] at hlen
      omega
    · have := hmax heS (by omega)
      omega

/-- **Leaves of finite trees.** In a tree with finitely many vertices, if some vertex `b` differs
from `a`, then some vertex other than `a` has degree one: a vertex farthest from `a`. -/
theorem IsTree.exists_ne_and_degree_eq_one [Finite Γ.V] (h : Γ.IsTree) {a b : Γ.V} (hb : b ≠ a) :
    ∃ v, v ≠ a ∧ Γ.degree v = 1 := by
  obtain ⟨w, hw, g, hg, hfar⟩ :=
    h.exists_mem_forall_tgt_notMem (S := {v | v ≠ a}) (fun ha ↦ ha rfl) ⟨b, hb⟩
  refine ⟨w, hw, degree_eq_one_iff.2 ⟨g, hg, fun e he ↦ ?_⟩⟩
  by_contra heg
  exact (hfar e he heg).2 (hfar e he heg).1

/-- **Finite trees without leaves away from a vertex.** In a tree with finitely many vertices in
which every vertex other than `a` has degree at least two, every vertex is `a`. -/
theorem IsTree.eq_of_two_le_degree [Finite Γ.V] (h : Γ.IsTree) {a : Γ.V}
    (hdeg : ∀ v, v ≠ a → 2 ≤ Γ.degree v) (v : Γ.V) : v = a := by
  by_contra hv
  obtain ⟨w, hw, hw₁⟩ := h.exists_ne_and_degree_eq_one hv
  have := hdeg w hw
  rw [hw₁] at this
  exact absurd this (by decide)

end SerreGraph

end TauCeti
