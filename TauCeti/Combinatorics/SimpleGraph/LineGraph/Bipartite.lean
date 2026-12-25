/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Induce

/-!
# Finite line graphs of bipartite graphs

The class of line graphs of finite bipartite graphs is closed under induced containment.
The witnessing graph can always be taken on a standard finite type, even if the original
bipartite graph has infinitely many vertices. This gives a universe-independent formulation
of one of the basic classes in the decomposition theorem for Berge graphs.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229, p. 53.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph is the line graph of a finite bipartite graph, up to isomorphism. -/
def IsLineGraphOfBipartite (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (B : SimpleGraph (Fin n)), B.IsBipartite ∧ Nonempty (G ≃g B.lineGraph)

theorem isLineGraphOfBipartite_def :
    G.IsLineGraphOfBipartite ↔
      ∃ (n : ℕ) (B : SimpleGraph (Fin n)), B.IsBipartite ∧ Nonempty (G ≃g B.lineGraph) :=
  Iff.rfl

/-- A line graph with a finite bipartite witness has finitely many vertices. -/
theorem IsLineGraphOfBipartite.finite (hG : G.IsLineGraphOfBipartite) : Finite V := by
  obtain ⟨_, _, _, ⟨e⟩⟩ := hG
  exact Finite.of_injective e e.injective

/-- A finite graph isomorphic to the line graph of any bipartite graph has a finite
bipartite witness. Isolated vertices of the witness can be discarded. -/
theorem Iso.isLineGraphOfBipartite [Finite V] (e : G ≃g H.lineGraph) (hH : H.IsBipartite) :
    G.IsLineGraphOfBipartite := by
  have hf : H.edgeSet.Finite := Set.finite_coe_iff.mp (Finite.of_equiv V e.toEquiv)
  let := (finite_edgeSet_iff_finite_support.mp hf).fintype
  let f := (H.induce H.support).overFinIso rfl
  have hb : (H.induce H.support).IsBipartite := hH.of_hom (Embedding.induce _).toHom
  refine ⟨_, _, (colorable_congr f).mp hb, ⟨?_⟩⟩
  exact (e.trans (lineGraphInduceIso (G := H) Set.Subset.rfl).symm).trans f.lineGraph

/-- Every finite induced subgraph of a bipartite graph's line graph is itself the line graph
of a finite bipartite graph. -/
theorem IsBipartite.isLineGraphOfBipartite_of_isIndContained [Finite V] (hH : H.IsBipartite)
    (h : G ⊴ H.lineGraph) : G.IsLineGraphOfBipartite := by
  obtain ⟨s, ⟨e⟩⟩ := isIndContained_iff_exists_iso_induce.mp h
  apply Iso.isLineGraphOfBipartite (e.trans (H.induceLineGraphIso s))
  exact hH.mono_left (H.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (Subtype.coe_image_subset _ s)))

/-- The class of line graphs of finite bipartite graphs is closed under induced containment. -/
theorem IsLineGraphOfBipartite.of_isIndContained (hH : H.IsLineGraphOfBipartite) (h : G ⊴ H) :
    G.IsLineGraphOfBipartite := by
  have := hH.finite
  have := Finite.of_injective h.some h.some.injective
  obtain ⟨_, _, hb, ⟨e⟩⟩ := hH
  exact hb.isLineGraphOfBipartite_of_isIndContained (h.trans e.isIndContained)

/-- Being the line graph of a finite bipartite graph is invariant under isomorphism. -/
theorem Iso.isLineGraphOfBipartite_iff (e : G ≃g H) :
    G.IsLineGraphOfBipartite ↔ H.IsLineGraphOfBipartite :=
  ⟨fun h ↦ h.of_isIndContained e.isIndContained', fun h ↦ h.of_isIndContained e.isIndContained⟩

end SimpleGraph
