/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DualGraph.Iso

/-!
# Finiteness of stable types of bordered domains

For fixed finite sets of interior and boundary special points and a fixed Euler characteristic of
the smoothing, there are only finitely many stable dual graphs of nodal domains with boundary up to
isomorphism. This is the discrete part of the compactness of stable domains: a sequence of stable
nodal domains with boundary and punctures of fixed topological type has a subsequence of constant
combinatorial type, before any analytic chart is chosen.

`TauCeti.BorderedDualGraph.exists_finset_stable_representatives` supplies actual stable dual graphs,
not only bounds on their numbers of components and nodes. The representatives have their
components, nodes and collapsed circles in `Type`, while the dual graph being represented may live
in any universe. The labels of the interior and boundary special points are preserved
individually, so original and auxiliary marks and the signs of the ends are never mixed. The domains
need not be connected; loops and multiple nodes are allowed.

The proof enumerates the possible endpoint, genus, boundary, collapsed-circle and marking
functions on standard finite carriers. Stability bounds the numbers of components, of nodes and of
collapsed circles, and the genus and number of boundary circles of every component, in terms of
`χ`, `#ι` and `#κ` alone (`TauCeti.BorderedDualGraph.IsStable.card_vertex_le` and the companion
bounds next to it), so finitely many carriers suffice. It does not choose an ordering of the
branches of the nodes invariant under automorphisms: the resulting isomorphisms are the
unordered-branch `TauCeti.BorderedDualGraph.Iso`. The argument follows the closed-curve
`TauCeti.DualGraph.exists_finset_stable_representatives`, extended to boundary nodes, collapsed
circles and boundary special points.

## Main results

* `TauCeti.BorderedDualGraph.exists_finset_representatives_of_bounds`: finitely many dual graphs
  represent every dual graph with bounded numbers of components, nodes and collapsed circles and
  bounded genera and numbers of boundary circles.
* `TauCeti.BorderedDualGraph.exists_finset_stable_representatives`: finitely many stable dual graphs
  represent every stable dual graph of a given Euler characteristic.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki and E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. **7** (2003), 799–888, arXiv:math/0308183, §4.1 and §4.4
  (stable punctured nodal Riemann surfaces and the finiteness of their combinatorial types).
-/

public noncomputable section

namespace TauCeti.BorderedDualGraph

open Finset

universe u v w

variable {ι : Type v} {κ : Type w}

-- The finite data used to enumerate dual graphs with `n` components, `m` interior nodes, `b`
-- boundary nodes and `c` collapsed circles, all of whose genera and numbers of boundary circles
-- are at most `N`.
private structure Presentation (ι : Type v) (κ : Type w) (n m b c N : ℕ) where
  endpoint : Fin m → Fin 2 → Fin n
  boundaryEndpoint : Fin b → Fin 2 → Fin n
  collapsedEndpoint : Fin c → Fin n
  genus : Fin n → Fin (N + 1)
  numBoundary : Fin n → Fin (N + 1)
  marking : ι → Fin n
  boundaryMarking : κ → Fin n
  numBoundary_boundaryEndpoint_pos : ∀ e i, 0 < (numBoundary (boundaryEndpoint e i) : ℕ)
  numBoundary_boundaryMarking_pos : ∀ j, 0 < (numBoundary (boundaryMarking j) : ℕ)

private instance [Finite ι] [Finite κ] {n m b c N : ℕ} :
    Finite (Presentation ι κ n m b c N) :=
  Finite.of_injective (fun d ↦ (d.endpoint, d.boundaryEndpoint, d.collapsedEndpoint, d.genus,
    d.numBoundary, d.marking, d.boundaryMarking)) fun d d' h ↦ by
    cases d
    cases d'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

private abbrev Presentation.toGraph {n m b c N : ℕ} (d : Presentation ι κ n m b c N) :
    BorderedDualGraph.{0} ι κ where
  Vertex := Fin n
  Edge := Fin m
  BoundaryEdge := Fin b
  CollapsedCircle := Fin c
  endpoint := d.endpoint
  boundaryEndpoint := d.boundaryEndpoint
  collapsedEndpoint := d.collapsedEndpoint
  genus x := d.genus x
  numBoundary x := d.numBoundary x
  marking := d.marking
  boundaryMarking := d.boundaryMarking
  numBoundary_boundaryEndpoint_pos := d.numBoundary_boundaryEndpoint_pos
  numBoundary_boundaryMarking_pos := d.numBoundary_boundaryMarking_pos

private abbrev BoundedPresentation (ι : Type v) (κ : Type w) (N : ℕ) :=
  Σ n : Fin (N + 1), Σ m : Fin (N + 1), Σ b : Fin (N + 1), Σ c : Fin (N + 1),
    Presentation ι κ n m b c N

/-- With bounded numbers of components, of interior and boundary nodes and of collapsed circles,
and bounded genera and numbers of boundary circles of the components, a finite family of dual
graphs on standard finite carriers represents every dual graph satisfying those bounds, up to an
isomorphism preserving the labels of all special points. -/
theorem exists_finset_representatives_of_bounds [Finite ι] [Finite κ] (N : ℕ) :
    ∃ S : Finset (BorderedDualGraph.{0} ι κ), ∀ G : BorderedDualGraph.{u} ι κ,
      Fintype.card G.Vertex ≤ N → Fintype.card G.Edge ≤ N → Fintype.card G.BoundaryEdge ≤ N →
      Fintype.card G.CollapsedCircle ≤ N → (∀ x, G.genus x ≤ N) → (∀ x, G.numBoundary x ≤ N) →
      ∃ H ∈ S, Nonempty (G.Iso H) := by
  classical
  let toGraph : BoundedPresentation ι κ N → BorderedDualGraph.{0} ι κ := fun d ↦ d.2.2.2.2.toGraph
  refine ⟨(Set.finite_range toGraph).toFinset, fun G hV hE hB hC hg hh ↦ ?_⟩
  let a := Fintype.equivFin G.Vertex
  let eE := Fintype.equivFin G.Edge
  let eB := Fintype.equivFin G.BoundaryEdge
  let eC := Fintype.equivFin G.CollapsedCircle
  let d : Presentation ι κ (Fintype.card G.Vertex) (Fintype.card G.Edge)
      (Fintype.card G.BoundaryEdge) (Fintype.card G.CollapsedCircle) N :=
    { endpoint := fun e k ↦ a (G.endpoint (eE.symm e) k)
      boundaryEndpoint := fun e k ↦ a (G.boundaryEndpoint (eB.symm e) k)
      collapsedEndpoint := fun c ↦ a (G.collapsedEndpoint (eC.symm c))
      genus := fun x ↦ ⟨G.genus (a.symm x), Nat.lt_succ_of_le (hg _)⟩
      numBoundary := fun x ↦ ⟨G.numBoundary (a.symm x), Nat.lt_succ_of_le (hh _)⟩
      marking := fun i ↦ a (G.marking i)
      boundaryMarking := fun j ↦ a (G.boundaryMarking j)
      numBoundary_boundaryEndpoint_pos := fun e i ↦ by
        simpa using G.numBoundary_boundaryEndpoint_pos (eB.symm e) i
      numBoundary_boundaryMarking_pos := fun j ↦ by
        simpa using G.numBoundary_boundaryMarking_pos j }
  let p : BoundedPresentation ι κ N :=
    ⟨⟨_, Nat.lt_succ_of_le hV⟩, ⟨_, Nat.lt_succ_of_le hE⟩, ⟨_, Nat.lt_succ_of_le hB⟩,
      ⟨_, Nat.lt_succ_of_le hC⟩, d⟩
  refine ⟨toGraph p, (Set.Finite.mem_toFinset _).mpr ⟨p, rfl⟩, ⟨?_⟩⟩
  exact
    { vertexEquiv := a
      edgeEquiv := eE
      boundaryEdgeEquiv := eB
      collapsedCircleEquiv := eC
      ends_edgeEquiv := fun e ↦ by
        simp [toGraph, p, d, ends_def, Sym2.map_mk]
      boundaryEnds_boundaryEdgeEquiv := fun e ↦ by
        simp [toGraph, p, d, boundaryEnds_def, Sym2.map_mk]
      collapsedEndpoint_collapsedCircleEquiv := fun c ↦ by simp [toGraph, p, d]
      genus_vertexEquiv := fun x ↦ by simp [toGraph, p, d]
      numBoundary_vertexEquiv := fun x ↦ by simp [toGraph, p, d]
      vertexEquiv_marking := fun i ↦ rfl
      vertexEquiv_boundaryMarking := fun j ↦ rfl }

/-- **Finiteness of stable types.** For a fixed Euler characteristic `χ` of the smoothing and fixed
finite sets of interior and boundary special points, finitely many stable dual graphs represent all
stable dual graphs of nodal domains with boundary, up to isomorphism preserving the labels of the
special points. Every representative is itself stable, with Euler characteristic `χ`. -/
theorem exists_finset_stable_representatives [Fintype ι] [Fintype κ] (χ : ℤ) :
    ∃ S : Finset (BorderedDualGraph.{0} ι κ),
      (∀ H ∈ S, H.IsStable ∧ H.eulerChar = χ) ∧
      ∀ G : BorderedDualGraph.{u} ι κ, G.IsStable → G.eulerChar = χ →
        ∃ H ∈ S, Nonempty (G.Iso H) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_representatives_of_bounds (ι := ι) (κ := κ)
    (3 * χ.natAbs + 2 * Fintype.card ι + Fintype.card κ + 5)
  refine ⟨S.filter (fun H ↦ H.IsStable ∧ H.eulerChar = χ), fun H hH ↦ (mem_filter.mp hH).2,
    fun G hG hχ ↦ ?_⟩
  have hV := hG.card_vertex_le
  have hN := hG.two_mul_card_edge_add_card_boundaryEdge_add_card_collapsedCircle_le
  have hgh := hG.four_mul_genus_add_two_mul_numBoundary_add_card_vertex_le
  rw [hχ] at hV hN hgh
  obtain ⟨H, hH, ⟨f⟩⟩ := hS G (by omega) (by omega) (by omega) (by omega)
    (fun x ↦ by have := hgh x; omega) (fun x ↦ by have := hgh x; omega)
  exact ⟨H, mem_filter.mpr ⟨hH, f.isStable_iff.mp hG, f.eulerChar_eq.symm.trans hχ⟩, ⟨f⟩⟩

end TauCeti.BorderedDualGraph
