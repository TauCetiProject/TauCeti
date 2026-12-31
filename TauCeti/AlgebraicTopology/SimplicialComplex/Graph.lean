/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The edge graph of a simplicial precomplex

The edge graph retains the ambient vertex type and takes its edges from the two-vertex faces
of the precomplex. The equivalence with those faces lets the mod-2 boundary support and the
graph of a prescribed triangulated loop use the same edge type when formalizing
Epstein's Theorem 1.7.

A complex is connected when any two of its vertices are joined by a walk in the edge graph. If all
vertices are joined to one vertex `x`, then a set that contains `x` and is closed under passing to
neighbours contains every face (`PreAbstractSimplicialComplex.subset_of_forall_neighbor`).

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107,
  [Theorem 1.7](https://doi.org/10.1007/BF02392203).
-/

public section

namespace PreAbstractSimplicialComplex

universe u

variable {ι : Type u} [DecidableEq ι]

/-- The graph on the ambient vertices of a precomplex, with edges its two-vertex faces. -/
def edgeGraph (A : PreAbstractSimplicialComplex ι) : SimpleGraph ι :=
  SimpleGraph.fromEdgeSet {p | p.toFinset ∈ A}

/-- Distinct vertices are adjacent exactly when their pair is a face. -/
@[simp] theorem edgeGraph_adj (A : PreAbstractSimplicialComplex ι) (a b : ι) :
    A.edgeGraph.Adj a b ↔ a ≠ b ∧ ({a, b} : Finset ι) ∈ A := by
  rw [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.toFinset_mk_eq, and_comm]

/-- An unordered pair is an edge exactly when its vertex set is a face of cardinality two. -/
theorem mem_edgeSet_edgeGraph (A : PreAbstractSimplicialComplex ι) (p : Sym2 ι) :
    p ∈ A.edgeGraph.edgeSet ↔ p.toFinset ∈ A ∧ p.toFinset.card = 2 := by
  rw [edgeGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
    Sym2.mem_diagSet]
  simp [Sym2.card_toFinset]

/-- If every vertex of a precomplex is joined to `x` by a walk in the edge graph, then a set that
contains `x` and is closed under passing to neighbours contains every face. The set may be
infinite. -/
theorem subset_of_forall_neighbor {A : PreAbstractSimplicialComplex ι}
    {s : Set ι} {x : ι} (hxs : x ∈ s)
    (hconn : ∀ ⦃y : ι⦄, ({y} : Finset ι) ∈ A → A.edgeGraph.Reachable x y)
    (hs : ∀ a ∈ s, ∀ w, w ≠ a → ({a, w} : Finset ι) ∈ A → w ∈ s) {σ : Finset ι} (hσ : σ ∈ A) :
    (σ : Set ι) ⊆ s := by
  intro y hy
  exact (hconn (singleton_mem_of_mem hσ (Finset.mem_coe.1 hy))).imp_of_adj (p := (· ∈ s))
    (fun a b hab ha ↦ let ⟨hne, h⟩ := (edgeGraph_adj A a b).mp hab; hs a ha b hne.symm h) hxs

/-- Inclusion of precomplexes gives inclusion of their edge graphs on the same vertices. -/
@[gcongr] theorem edgeGraph_mono {A B : PreAbstractSimplicialComplex ι} (hAB : A ≤ B) :
    A.edgeGraph ≤ B.edgeGraph := by
  unfold edgeGraph
  exact SimpleGraph.fromEdgeSet_mono (fun _ hp => hAB hp)

/-- Two vertices of a face are joined in the edge graph. -/
theorem reachable_edgeGraph_of_mem_of_mem {A : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    {v w : ι} (hσ : σ ∈ A) (hv : v ∈ σ) (hw : w ∈ σ) : A.edgeGraph.Reachable v w := by
  obtain rfl | hvw := eq_or_ne v w
  · rfl
  · exact SimpleGraph.Adj.reachable <| (A.edgeGraph_adj v w).mpr ⟨hvw,
      A.isRelLowerSet_faces.mem_of_le hσ (by simp [Finset.insert_subset_iff, hv, hw])
        (Finset.insert_nonempty v {w})⟩

/-- The edges of the graph correspond to the two-vertex faces of the precomplex
by restricting `SimpleGraph.topEdgeSetEquivFinsetCardTwo`. -/
noncomputable def edgeGraphEdgeEquiv (A : PreAbstractSimplicialComplex ι) :
    A.edgeGraph.edgeSet ≃ {e : Finset ι // e ∈ A ∧ e.card = 2} := by
  let edges := Equiv.subtypeSubtypeEquivSubtype
    (p := (· ∈ (⊤ : SimpleGraph ι).edgeSet)) (q := (· ∈ A.edgeGraph.edgeSet))
    (fun {_} hp => SimpleGraph.edgeSet_mono (le_top : A.edgeGraph ≤ ⊤) hp)
  let faces := Equiv.subtypeSubtypeEquivSubtype
    (p := fun e : Finset ι => e.card = 2) (q := fun e => e ∈ A ∧ e.card = 2)
    (fun {_} he => he.2)
  refine edges.symm.trans
    (((SimpleGraph.topEdgeSetEquivFinsetCardTwo ι).subtypeEquiv ?_).trans faces)
  intro p
  simpa only [SimpleGraph.coe_topEdgeSetEquivFinsetCardTwo_apply] using
    A.mem_edgeSet_edgeGraph p.val

/-- The forward equivalence sends an edge to its vertex set. -/
@[simp] theorem coe_edgeGraphEdgeEquiv_apply (A : PreAbstractSimplicialComplex ι)
    (p : A.edgeGraph.edgeSet) : (A.edgeGraphEdgeEquiv p : Finset ι) = p.val.toFinset := by
  simp only [edgeGraphEdgeEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.subtypeSubtypeEquivSubtype_apply_coe, SimpleGraph.coe_topEdgeSetEquivFinsetCardTwo_apply,
    Equiv.subtypeSubtypeEquivSubtype_symm_apply_coe_coe]

/-- The forward equivalence sends the edge `s(a, b)` to the face `{a, b}`. -/
@[simp] theorem edgeGraphEdgeEquiv_apply_mk (A : PreAbstractSimplicialComplex ι) {a b : ι}
    (hEdge : s(a, b) ∈ A.edgeGraph.edgeSet) :
    A.edgeGraphEdgeEquiv ⟨s(a, b), hEdge⟩ =
      ⟨{a, b}, by
        simpa only [mem_edgeSet_edgeGraph, Sym2.toFinset_mk_eq] using hEdge⟩ := by
  apply Subtype.ext
  simp only [coe_edgeGraphEdgeEquiv_apply, Sym2.toFinset_mk_eq]

/-- The edge produced by the inverse equivalence has the original face as its vertex set. -/
@[simp] theorem toFinset_edgeGraphEdgeEquiv_symm_apply (A : PreAbstractSimplicialComplex ι)
    (e : {e : Finset ι // e ∈ A ∧ e.card = 2}) :
    (A.edgeGraphEdgeEquiv.symm e).val.toFinset = e.val := by
  rw [← coe_edgeGraphEdgeEquiv_apply, Equiv.apply_symm_apply]

/-- The inverse equivalence sends the two-vertex face `{a, b}` to the edge `s(a, b)`. -/
@[simp] theorem edgeGraphEdgeEquiv_symm_apply_pair (A : PreAbstractSimplicialComplex ι) {a b : ι}
    (hFace : ({a, b} : Finset ι) ∈ A ∧ ({a, b} : Finset ι).card = 2) :
    A.edgeGraphEdgeEquiv.symm ⟨{a, b}, hFace⟩ =
      ⟨s(a, b), by
        simpa only [mem_edgeSet_edgeGraph, Sym2.toFinset_mk_eq] using hFace⟩ := by
  rw [Equiv.symm_apply_eq, edgeGraphEdgeEquiv_apply_mk]

/-- A finite face family gives a finite edge set on any ambient vertex type. -/
instance finite_edgeSet_edgeGraph (A : PreAbstractSimplicialComplex ι) [Finite A.faces] :
    Finite A.edgeGraph.edgeSet :=
  A.edgeGraphEdgeEquiv.finite_iff.mpr
    ((Set.toFinite A.faces).subset (t := {e | e ∈ A ∧ e.card = 2}) (fun _ he => he.1)).to_subtype

end PreAbstractSimplicialComplex
