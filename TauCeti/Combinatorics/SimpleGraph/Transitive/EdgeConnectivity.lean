/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import TauCeti.Combinatorics.Graph.Connectivity.CutCapacity

/-!
# Edge boundaries in vertex-transitive graphs

In a finite connected vertex-transitive graph every nonempty proper vertex set `S` has at least
`k` boundary edges, where `k` is the common degree of the vertices; that is, the edge connectivity
of the graph equals its degree.

The proof uses *atoms*. Let `λ` be the least size of the edge boundary of a nonempty proper set
and let `A` be a smallest nonempty proper set whose boundary has `λ` edges. Since the cut
function is symmetric submodular, it is posimodular: `|∂(A \ B)| + |∂(B \ A)| ≤ |∂A| + |∂B|`
(`TauCeti.IsSymmSubmodular.sdiff_add_sdiff_le`). Hence two distinct such sets of the same size
are disjoint, and since automorphisms permute them, every automorphism moving a vertex of `A`
to a vertex of `A` maps `A` onto itself. The graph is connected, so some vertex of `A` has a
neighbour outside `A`, and by transitivity on `A` every vertex of `A` has one: `λ ≥ |A|`.
Counting degrees inside `A` gives `k |A| ≤ |A| (|A| - 1) + λ`, and the two bounds force `λ ≥ k`.

## Main results

* `SimpleGraph.IsVertexTransitive.degree_le_card_edgeBoundary`: in a finite preconnected
  vertex-transitive graph, every nonempty proper vertex set has at least `deg v` boundary pairs.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §3.3, Lemma 3.3.1 and Theorem 3.3.2 (after W. Mader, 1971).
* W. Mader, *Minimale n-fach kantenzusammenhängende Graphen*, Math. Ann. 191 (1971), 21–28.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two smallest nonempty proper sets with the least edge boundary that share a vertex are
equal. Here `A` attains the least boundary size `#(G.edgeBoundary A)`, is of least size among the
sets attaining it, and `B` is another such set. -/
private lemma eq_of_mem_of_isAtom {A B : Finset V}
    (hmin : ∀ T : Finset V, T.Nonempty → T ≠ univ → #(G.edgeBoundary A) ≤ #(G.edgeBoundary T))
    (hcard : ∀ T : Finset V, T.Nonempty → T ≠ univ →
      #(G.edgeBoundary T) = #(G.edgeBoundary A) → #A ≤ #T)
    (hB : #(G.edgeBoundary B) = #(G.edgeBoundary A)) (hBA : #B = #A) {x : V} (hxA : x ∈ A)
    (hxB : x ∈ B) : A = B := by
  by_contra hne
  have hAB : (A \ B).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h ↦ hne (eq_of_subset_of_card_le h hBA.le)
  have hBA' : (B \ A).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h ↦ hne (eq_of_subset_of_card_le h hBA.ge).symm
  have hAB' : A \ B ≠ univ := fun h ↦ by simpa [hxB] using eq_univ_iff_forall.1 h x
  have hBA'' : B \ A ≠ univ := fun h ↦ by simpa [hxA] using eq_univ_iff_forall.1 h x
  -- Posimodularity of the cut function.
  have hpos := G.isSymmSubmodular_unitCutCapacity.sdiff_add_sdiff_le A B
  simp only [← card_edgeBoundary_eq_unitCutCapacity] at hpos
  have h1 := hmin _ hAB hAB'
  have h2 := hmin _ hBA' hBA''
  have h3 := hcard _ hAB hAB' (by omega)
  have h4 : #(A \ B) < #A := card_lt_card ⟨sdiff_subset, fun h ↦ by simpa [hxB] using h hxA⟩
  omega

/-- If every vertex of a nonempty set `A` has degree at least `k` and a neighbour outside `A`,
then `A` has at least `k` boundary pairs: there are at least `|A|` of them, and at least
`|A| (k - |A| + 1)` since each vertex has at most `|A| - 1` neighbours inside `A`. -/
private lemma le_card_edgeBoundary_of_forall_exists {A : Finset V} {k : ℕ} (hA : A.Nonempty)
    (hdeg : ∀ x ∈ A, k ≤ G.degree x) (hout : ∀ x ∈ A, ∃ y, (x, y) ∈ G.edgeBoundary A) :
    k ≤ #(G.edgeBoundary A) := by
  have hsum := G.sum_degree_eq_card_interedges_add_card_edgeBoundary A
  have hsum' : #A * k ≤ ∑ x ∈ A, G.degree x := by
    simpa [mul_comm] using card_nsmul_le_sum A (fun x ↦ G.degree x) k hdeg
  have hinner : #(G.interedges A A) ≤ #A.offDiag :=
    card_le_card fun p hp ↦ by
      rw [mem_interedges_iff] at hp
      exact mem_offDiag.2 ⟨hp.1, hp.2.1, hp.2.2.ne⟩
  rw [offDiag_card] at hinner
  have hA_le : #A ≤ #(G.edgeBoundary A) :=
    card_le_card_of_surjOn Prod.fst fun x hx ↦ by
      obtain ⟨y, hy⟩ := hout x hx
      exact ⟨(x, y), hy, rfl⟩
  -- With `|A| = a + 1` and `|∂A| < k`: `(a + 1) k ≤ (a + 1) a + |∂A|` contradicts `a + 2 ≤ k`.
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_one_of_ne_zero hA.card_pos.ne'
  rw [ha] at hsum' hinner hA_le
  by_contra! hlt
  have hk : a * (a + 2) ≤ a * k := Nat.mul_le_mul_left a (by omega)
  have hsq : (a + 1) * (a + 1) - (a + 1) = a * (a + 1) := by
    rw [Nat.mul_add_one, Nat.add_sub_cancel, Nat.mul_comm]
  rw [hsq] at hinner
  nlinarith

/-- **Mader's theorem** (Godsil–Royle, Theorem 3.3.2). In a finite preconnected vertex-transitive
graph, every nonempty proper vertex set `S` has at least `deg v` boundary pairs, for any vertex
`v`: the edge connectivity equals the degree. -/
theorem IsVertexTransitive.degree_le_card_edgeBoundary (hvt : G.IsVertexTransitive)
    (hG : G.Preconnected) {S : Finset V} (hS : S.Nonempty) (hS' : S ≠ univ) (v : V) :
    G.degree v ≤ #(G.edgeBoundary S) := by
  -- `T₀` minimizes the boundary size among nonempty proper sets, and `A` is a smallest nonempty
  -- proper set attaining that size.
  set P := (univ : Finset (Finset V)).filter fun T ↦ T.Nonempty ∧ T ≠ univ with hP
  have hmemP {T : Finset V} : T ∈ P ↔ T.Nonempty ∧ T ≠ univ := by simp [hP]
  obtain ⟨T₀, hT₀P, hT₀⟩ :=
    P.exists_min_image (fun T ↦ #(G.edgeBoundary T)) ⟨S, hmemP.2 ⟨hS, hS'⟩⟩
  obtain ⟨A, hAQ, hA⟩ :=
    (P.filter fun T ↦ #(G.edgeBoundary T) = #(G.edgeBoundary T₀)).exists_min_image
      card ⟨T₀, mem_filter.2 ⟨hT₀P, rfl⟩⟩
  rw [mem_filter, hmemP] at hAQ
  obtain ⟨⟨hAne, hAuniv⟩, hAT₀⟩ := hAQ
  have hmin (T : Finset V) (hT : T.Nonempty) (hT' : T ≠ univ) :
      #(G.edgeBoundary A) ≤ #(G.edgeBoundary T) :=
    hAT₀ ▸ hT₀ T (hmemP.2 ⟨hT, hT'⟩)
  have hcard (T : Finset V) (hT : T.Nonempty) (hT' : T ≠ univ)
      (hTA : #(G.edgeBoundary T) = #(G.edgeBoundary A)) : #A ≤ #T :=
    hA T (mem_filter.2 ⟨hmemP.2 ⟨hT, hT'⟩, hTA.trans hAT₀⟩)
  refine le_trans ?_ (hmin S hS hS')
  refine le_card_edgeBoundary_of_forall_exists hAne (fun x _ ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.1 hvt v x
    exact (φ.degree_eq v).ge
  -- An automorphism moving a vertex of `A` to `x ∈ A` maps `A` onto itself, so it carries a
  -- boundary pair of `A` to a boundary pair starting at `x`.
  obtain ⟨⟨a, b⟩, hab⟩ := hG.edgeBoundary_nonempty hAne hAuniv
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.1 hvt a x
  have hφA := φ.edgeBoundary_map A
  have hmap : A.map φ.toEquiv.toEmbedding = A := by
    refine (eq_of_mem_of_isAtom hmin hcard (by rw [hφA, card_map]) (card_map _) hx ?_).symm
    rw [← hφ]
    exact mem_map_of_mem _ (mem_edgeBoundary.1 hab).1
  refine ⟨φ b, ?_⟩
  rw [← hmap, hφA, ← hφ]
  exact mem_map_of_mem _ hab

end SimpleGraph
