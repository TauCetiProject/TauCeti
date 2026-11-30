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

A leaf of a Serre graph is a vertex of degree one. In a tree with finitely many vertices, every
vertex `a` other than which there is some vertex is avoided by a leaf
(`SerreGraph.IsTree.exists_ne_and_degree_eq_one`): a vertex `w` farthest from `a` is reached from
`a` by a reduced path ending in a dart `g`, and a dart issuing from `w` other than the reverse of
`g` would extend that path to a longer reduced path, hence to a vertex farther from `a`.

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

/-- **Leaves of finite trees.** In a tree with finitely many vertices, if some vertex `b` differs
from `a`, then some vertex other than `a` has degree one: a vertex farthest from `a`. -/
theorem IsTree.exists_ne_and_degree_eq_one [Finite Γ.V] (h : Γ.IsTree) {a b : Γ.V} (hb : b ≠ a) :
    ∃ v, v ≠ a ∧ Γ.degree v = 1 := by
  obtain ⟨w, -, hmax⟩ :=
    Set.Finite.exists_maximalFor (Γ.dist a) Set.univ (Set.toFinite _) ⟨b, trivial⟩
  obtain ⟨q, hq, -⟩ := h.existsUnique_isReduced a w
  cases q with
  | nil =>
    -- The farthest vertex is `a` itself, so `b` is at distance zero from `a`.
    have hw : Γ.dist a a = 0 := (dist_eq_zero_iff ⟨Quiver.Path.nil⟩).2 rfl
    have hab := hmax (Set.mem_univ b) (by rw [hw]; exact Nat.zero_le _)
    exact absurd ((dist_eq_zero_iff (h.nonempty_path a b)).1 (by omega)).symm hb
  | cons q g =>
    have hlen := h.isAcyclic.dist_eq_length hq
    simp only [Quiver.Path.length_cons] at hlen
    refine ⟨w, fun hw ↦ ?_, degree_eq_one_iff.2 ⟨Γ.rev g.val, by simp [g.property.2], ?_⟩⟩
    · rw [hw, (dist_eq_zero_iff ⟨Quiver.Path.nil⟩).2 rfl] at hlen
      omega
    -- A dart at the end other than the reverse of `g` extends `q.cons g` to a longer reduced path.
    intro e hes
    by_contra her
    have hr : Path.IsReduced Γ ((q.cons g).cons ⟨e, hes, rfl⟩) :=
      (Path.isReduced_cons_cons Γ _ _ _).2 ⟨hq, her⟩
    have hlen' := h.isAcyclic.dist_eq_length hr
    simp only [Quiver.Path.length_cons] at hlen'
    have := hmax (Set.mem_univ (Γ.tgt e)) (by omega)
    omega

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
