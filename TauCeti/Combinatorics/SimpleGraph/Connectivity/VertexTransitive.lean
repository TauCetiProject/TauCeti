/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeBoundary
import TauCeti.Data.Finset.Card
import TauCeti.Data.Finset.Max
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic

/-!
# Connectivity of vertex-transitive graphs

A finite connected `k`-regular graph on at least two vertices has edge connectivity at most `k`
(and vertex connectivity at most `k` on at least three vertices). For connected vertex-transitive
graphs on at least two vertices the edge connectivity is exactly `k` (Mader), and on at least
three vertices the vertex connectivity is at least `2 (k + 1) / 3` (Watkins, Mader). Both proofs
use *atoms*: the automorphism group permutes the extremal sets of least size, and two of them are
equal or disjoint.

* **Edge atoms.** On a finite vertex type, the edge connectivity is the least size of the edge
  boundary `G.edgeBoundary S` of a nonempty proper vertex set `S`. An edge atom is such an `S` of
  least boundary size, and of least size among those. Submodularity of the cut function
  (`SimpleGraph.isSymmSubmodular_unitCutCapacity`) shows that two edge atoms that meet are equal,
  so every vertex of an edge atom has a neighbour outside it, and a count of the pairs inside and
  leaving the atom bounds its boundary below by `k`.
* **Vertex atoms.** A fragment is a nonempty vertex set `F` whose exterior (vertices neither in
  `F` nor adjacent to `F`) is nonempty; let `κ₀` be the least number of outside neighbours of a
  fragment. A vertex atom is a fragment with `κ₀` neighbours and of least size `a` among those.
  The crossing argument on the three-by-three partitions of two fragments shows that an atom
  meeting a fragment lies in it, so atoms are blocks of imprimitivity, the neighbourhood of an
  atom is a union of atoms, and `2 a ≤ κ₀`. Counting the
  neighbours of a vertex of the atom gives `k + 1 ≤ a + κ₀`, and `κ₀` is at most the vertex
  connectivity, which gives `2 (k + 1) ≤ 3 κ₀`.

## Main results

* `SimpleGraph.edgeConnectivity_eq_of_isVertexTransitive`: **Mader's theorem**, a connected
  vertex-transitive `k`-regular graph on at least two vertices has edge connectivity `k`.
* `SimpleGraph.two_mul_succ_le_three_mul_vertexConnectivity_of_isVertexTransitive`:
  **the Watkins–Mader bound**, a connected vertex-transitive `k`-regular graph on at least three
  vertices has vertex connectivity `κ` with `2 (k + 1) ≤ 3 κ`.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §3.3 (Lemma 3.3.3) and §3.4 (Theorem 3.4.2, Lemma 3.4.3, Theorem 3.4.4).
* W. Mader, *Minimale n-fach kantenzusammenhängende Graphen*, Math. Ann. 191 (1971), 21–28.
* M. E. Watkins, *Connectivity of transitive graphs*, J. Combin. Theory 8 (1970), 23–29.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section EdgeBoundary

variable [DecidableEq V]

/-- Let `A` be an edge atom: a nonempty proper vertex set with the fewest boundary pairs, and of
least size among such sets. Then a vertex set `B` with as few boundary pairs and as many vertices
as `A` that meets `A` is equal to `A`. -/
private theorem eq_of_isEdgeAtom {A B : Finset V}
    (hmin : ∀ S : Finset V, S.Nonempty → S ≠ univ → #(G.edgeBoundary A) ≤ #(G.edgeBoundary S))
    (hmin' : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      #(G.edgeBoundary S) ≤ #(G.edgeBoundary A) → #A ≤ #S)
    (hB : #(G.edgeBoundary B) = #(G.edgeBoundary A))
    (hBA : #B = #A) (hAB : (A ∩ B).Nonempty) : A = B := by
  have hA : A.Nonempty := hAB.mono inter_subset_left
  by_cases hA' : A = univ
  · subst hA'
    exact (eq_univ_of_card B (by rw [hBA, card_univ])).symm
  have hsub := (TauCeti.isSubmodular_def _).1 G.isSymmSubmodular_unitCutCapacity.submodular A B
  simp only [← card_edgeBoundary_eq_unitCutCapacity] at hsub
  -- The complement of `A` is a competitor, so `A` has at most half of the vertices.
  have hAc : #A ≤ #Aᶜ := hmin' Aᶜ (ne_empty_iff_nonempty.1 (by simpa using hA'))
    (compl_ne_univ_iff_nonempty _ |>.2 hA) (by rw [card_edgeBoundary_compl])
  rw [card_compl] at hAc
  have hcard := card_union_add_card_inter A B
  have hpos := hAB.card_pos
  have hABu : A ∪ B ≠ univ := by
    intro hU
    rw [hU, card_univ] at hcard
    omega
  have h1 := hmin _ (hA.mono subset_union_left) hABu
  have h2 := hmin' _ hAB (fun h ↦ hA' (eq_univ_of_forall fun x ↦
    inter_subset_left (h ▸ mem_univ x))) (by omega)
  have h3 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left h2
  exact eq_of_subset_of_card_le (inter_eq_left.1 h3) hBA.le

end EdgeBoundary

variable (G)

/-- **Mader's theorem** (Godsil–Royle, Lemma 3.3.3). A connected vertex-transitive `k`-regular
graph on at least two vertices has edge connectivity `k`. -/
theorem edgeConnectivity_eq_of_isVertexTransitive [Nontrivial V] (hG : G.Connected)
    (hvt : IsVertexTransitive G) {k : ℕ} (hk : G.IsRegularOfDegree k) :
    G.edgeConnectivity = k := by
  classical
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  refine le_antisymm (by simpa [hk u] using G.edgeConnectivity_le_degree u) ?_
  rw [le_edgeConnectivity_iff_forall_le_card_edgeBoundary]
  -- Choose an edge atom `A`.
  obtain ⟨A, hA, hAmin⟩ := exists_lexMin {S : Finset V | S.Nonempty ∧ S ≠ univ}
    ⟨{u}, by simp⟩ (fun S ↦ #(G.edgeBoundary S)) card
  simp only [mem_filter, mem_univ, true_and, and_imp] at hA hAmin
  -- The images of `A` under automorphisms are edge atoms, so they are equal to `A` or disjoint
  -- from it; hence every vertex of `A` has a neighbour outside `A`, as some vertex of `A` does.
  have hout : ∀ x ∈ A, ∃ y ∉ A, G.Adj x y := by
    obtain ⟨⟨x₀, y₀⟩, hxy⟩ := hG.preconnected.edgeBoundary_nonempty hA.1 hA.2
    rw [mk_mem_edgeBoundary] at hxy
    intro x hx
    obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.1 hvt x₀ x
    have hφ : A = A.image φ := eq_of_isEdgeAtom (fun S hS hS' ↦ (hAmin S hS hS').1)
      (fun S hS hS' ↦ (hAmin S hS hS').2) (φ.card_edgeBoundary_image A)
      (card_image_of_injective _ φ.injective) ⟨φ x₀, mem_inter.2 ⟨hx, mem_image_of_mem φ hxy.1⟩⟩
    refine ⟨φ y₀, ?_, φ.map_adj_iff.2 hxy.2.2⟩
    rw [hφ, φ.injective.mem_finset_image]
    exact hxy.2.1
  intro S hS hS'
  exact (hk.le_card_edgeBoundary hA.1 hout).trans (hAmin S hS hS').1

variable {G}

/-! ### Fragments and vertex atoms -/

section Fragment

variable [DecidableEq V]

/-- The vertex boundary of `B ∩ F` lies in the cells of the partitions `B, ∂B, (B ∪ ∂B)ᶜ` and
`F, ∂F, (F ∪ ∂F)ᶜ` adjacent to `B ∩ F`. -/
private theorem vertexBoundary_inter_subset {B F : Finset V} :
    G.vertexBoundary (B ∩ F) ⊆
      B ∩ G.vertexBoundary F ∪ G.vertexBoundary B ∩ F ∪
        G.vertexBoundary B ∩ G.vertexBoundary F := by
  intro y hy
  obtain ⟨hy, x, hx, hxy⟩ := mem_vertexBoundary.1 hy
  rw [mem_inter] at hx hy
  have h1 := mem_or_mem_vertexBoundary hx.1 hxy
  have h2 := mem_or_mem_vertexBoundary hx.2 hxy
  simp only [mem_union, mem_inter]
  tauto

/-- The vertex boundary of `(B ∪ ∂B)ᶜ ∩ (F ∪ ∂F)ᶜ` lies in the cells of the partitions
`B, ∂B, (B ∪ ∂B)ᶜ` and `F, ∂F, (F ∪ ∂F)ᶜ` adjacent to `(B ∪ ∂B)ᶜ ∩ (F ∪ ∂F)ᶜ`. -/
private theorem vertexBoundary_compl_inter_subset {B F : Finset V} :
    G.vertexBoundary ((B ∪ G.vertexBoundary B)ᶜ ∩ (F ∪ G.vertexBoundary F)ᶜ) ⊆
      (B ∪ G.vertexBoundary B)ᶜ ∩ G.vertexBoundary F ∪
        G.vertexBoundary B ∩ (F ∪ G.vertexBoundary F)ᶜ ∪
        G.vertexBoundary B ∩ G.vertexBoundary F := by
  intro y hy
  obtain ⟨hy, z, hz, hzy⟩ := mem_vertexBoundary.1 hy
  rw [mem_inter] at hz hy
  have h1 : y ∉ B := fun hyB ↦
    mem_compl.1 hz.1 (mem_union.2 (mem_or_mem_vertexBoundary hyB hzy.symm))
  have h2 : y ∉ F := fun hyF ↦
    mem_compl.1 hz.2 (mem_union.2 (mem_or_mem_vertexBoundary hyF hzy.symm))
  simp only [mem_union, mem_inter, mem_compl, not_or] at hy ⊢
  tauto

/-- Counting the cells of the partitions `B, ∂B, (B ∪ ∂B)ᶜ` and `F, ∂F, (F ∪ ∂F)ᶜ`: the two
corners around `B ∩ F` and around `(B ∪ ∂B)ᶜ ∩ (F ∪ ∂F)ᶜ` have together at most
`|∂B| + |∂F|` vertices. -/
private theorem card_corner_add_card_corner_le {B F : Finset V} :
    #(B ∩ G.vertexBoundary F ∪ G.vertexBoundary B ∩ F ∪
        G.vertexBoundary B ∩ G.vertexBoundary F) +
      #((B ∪ G.vertexBoundary B)ᶜ ∩ G.vertexBoundary F ∪
        G.vertexBoundary B ∩ (F ∪ G.vertexBoundary F)ᶜ ∪
        G.vertexBoundary B ∩ G.vertexBoundary F) ≤
      #(G.vertexBoundary B) + #(G.vertexBoundary F) := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
    List.sum_map_card_le_of_forall_sum_map_ite_le
      [B ∩ G.vertexBoundary F ∪ G.vertexBoundary B ∩ F ∪
        G.vertexBoundary B ∩ G.vertexBoundary F,
       (B ∪ G.vertexBoundary B)ᶜ ∩ G.vertexBoundary F ∪
        G.vertexBoundary B ∩ (F ∪ G.vertexBoundary F)ᶜ ∪
        G.vertexBoundary B ∩ G.vertexBoundary F]
      [G.vertexBoundary B, G.vertexBoundary F] fun v ↦ by
        have : v ∈ B → v ∉ G.vertexBoundary B :=
          fun h ↦ Finset.disjoint_left.1 (G.disjoint_vertexBoundary B) h
        have : v ∈ F → v ∉ G.vertexBoundary F :=
          fun h ↦ Finset.disjoint_left.1 (G.disjoint_vertexBoundary F) h
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          mem_union, mem_inter, mem_compl, not_or]
        grind

/-- Counting the cells of the partitions `B, ∂B, (B ∪ ∂B)ᶜ` and `F, ∂F, (F ∪ ∂F)ᶜ`: the corner
around `B ∩ F`, the exterior `(F ∪ ∂F)ᶜ`, and `B ∩ F` have together at most as many vertices
as `∂B`, `B`, and `(B ∪ ∂B)ᶜ ∩ (F ∪ ∂F)ᶜ`. -/
private theorem card_corner_add_card_compl_add_card_inter {B F : Finset V} :
    #(B ∩ G.vertexBoundary F ∪ G.vertexBoundary B ∩ F ∪
        G.vertexBoundary B ∩ G.vertexBoundary F) +
      #(F ∪ G.vertexBoundary F)ᶜ + #(B ∩ F) ≤
      #(G.vertexBoundary B) + #B +
        #((B ∪ G.vertexBoundary B)ᶜ ∩ (F ∪ G.vertexBoundary F)ᶜ) := by
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using
    List.sum_map_card_le_of_forall_sum_map_ite_le
      [B ∩ G.vertexBoundary F ∪ G.vertexBoundary B ∩ F ∪
        G.vertexBoundary B ∩ G.vertexBoundary F,
       (F ∪ G.vertexBoundary F)ᶜ, B ∩ F]
      [G.vertexBoundary B, B, (B ∪ G.vertexBoundary B)ᶜ ∩ (F ∪ G.vertexBoundary F)ᶜ] fun v ↦ by
        have : v ∈ B → v ∉ G.vertexBoundary B :=
          fun h ↦ Finset.disjoint_left.1 (G.disjoint_vertexBoundary B) h
        have : v ∈ F → v ∉ G.vertexBoundary F :=
          fun h ↦ Finset.disjoint_left.1 (G.disjoint_vertexBoundary F) h
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          mem_union, mem_inter, mem_compl, not_or]
        grind

/-- **The crossing lemma for fragments.** Let `κ` be the least size of `∂F` over the nonempty
`F` with nonempty exterior `(F ∪ ∂F)ᶜ`, and `a` the least size of such an `F` with
`|∂F| ≤ κ`. If `B` is an atom (`|∂B| ≤ κ`, `|B| ≤ a`) meeting a set `F` with nonempty
exterior and `|∂F| ≤ κ`, then `B ⊆ F`. -/
private theorem subset_of_inter_nonempty {κ a : ℕ}
    (hmin : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      κ ≤ #(G.vertexBoundary F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      #(G.vertexBoundary F) ≤ κ → a ≤ #F)
    {B F : Finset V} (hBκ : #(G.vertexBoundary B) ≤ κ) (hBa : #B ≤ a)
    (hF' : (F ∪ G.vertexBoundary F)ᶜ.Nonempty) (hFκ : #(G.vertexBoundary F) ≤ κ)
    (hBF : (B ∩ F).Nonempty) : B ⊆ F := by
  have hF : F.Nonempty := hBF.mono inter_subset_right
  -- `B ∩ F` has the exterior of `F` in its exterior.
  have hXfar : (B ∩ F ∪ G.vertexBoundary (B ∩ F))ᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := hF'
    simp only [mem_compl, mem_union, not_or, mem_vertexBoundary, not_and, not_exists] at hz
    refine ⟨z, mem_compl.2 (mem_union.not.2 (not_or.2
      ⟨fun h ↦ hz.1 (mem_inter.1 h).2, fun h ↦ ?_⟩))⟩
    obtain ⟨-, x, hx, hxz⟩ := mem_vertexBoundary.1 h
    exact hz.2 hz.1 x (mem_inter.1 hx).2 hxz
  have hX := hmin _ hBF hXfar
  have hcX := card_le_card (vertexBoundary_inter_subset (G := G) (B := B) (F := F))
  -- The exterior of `F` is a competitor, so it has at least `a` vertices.
  have hfarF : a ≤ #(F ∪ G.vertexBoundary F)ᶜ :=
    hmin' _ hF' (hF.mono (G.subset_compl_compl_union_vertexBoundary F))
      ((card_le_card (G.vertexBoundary_compl_union_vertexBoundary_subset F)).trans hFκ)
  have h4 := card_corner_add_card_compl_add_card_inter (G := G) (B := B) (F := F)
  -- Hence `(B ∪ ∂B)ᶜ ∩ (F ∪ ∂F)ᶜ` is at least as large as `B ∩ F`, so it is nonempty.
  have hY : ((B ∪ G.vertexBoundary B)ᶜ ∩ (F ∪ G.vertexBoundary F)ᶜ).Nonempty := by
    rw [← card_pos]
    have := hBF.card_pos
    omega
  have hYfar : (((B ∪ G.vertexBoundary B)ᶜ ∩ (F ∪ G.vertexBoundary F)ᶜ) ∪
      G.vertexBoundary ((B ∪ G.vertexBoundary B)ᶜ ∩ (F ∪ G.vertexBoundary F)ᶜ))ᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hBF
    have hxB := (mem_inter.1 hx).1
    refine ⟨x, mem_compl.2 (mem_union.not.2 (not_or.2
      ⟨fun h ↦ (mem_compl.1 (mem_inter.1 h).1) (mem_union_left _ hxB), fun h ↦ ?_⟩))⟩
    obtain ⟨-, y, hy, hyx⟩ := mem_vertexBoundary.1 h
    exact (mem_compl.1 (mem_inter.1 hy).1)
      (mem_union.2 (mem_or_mem_vertexBoundary hxB hyx.symm))
  have hY' := hmin _ hY hYfar
  have hcY := card_le_card (vertexBoundary_compl_inter_subset (G := G) (B := B) (F := F))
  have h3 := card_corner_add_card_corner_le (G := G) (B := B) (F := F)
  -- So `|∂(B ∩ F)| ≤ κ`, and `B ∩ F` is a competitor contained in the atom `B`.
  have hX' := hmin' _ hBF hXfar (by omega)
  exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega))

variable (G) in
/-- An atom for the thresholds `κ` and `a`: a nonempty vertex set with nonempty exterior, at
most `κ` vertices in its vertex boundary, and at most `a` vertices. -/
private structure IsAtom (κ a : ℕ) (C : Finset V) : Prop where
  nonempty : C.Nonempty
  compl_nonempty : (C ∪ G.vertexBoundary C)ᶜ.Nonempty
  card_vertexBoundary_le : #(G.vertexBoundary C) ≤ κ
  card_le : #C ≤ a

/-- Two atoms that meet are equal. -/
private theorem IsAtom.eq {κ a : ℕ}
    (hmin : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      κ ≤ #(G.vertexBoundary F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      #(G.vertexBoundary F) ≤ κ → a ≤ #F)
    {B C : Finset V} (hB : G.IsAtom κ a B) (hC : G.IsAtom κ a C) (h : (B ∩ C).Nonempty) :
    B = C :=
  subset_antisymm
    (subset_of_inter_nonempty hmin hmin' hB.card_vertexBoundary_le hB.card_le hC.compl_nonempty
      hC.card_vertexBoundary_le h)
    (subset_of_inter_nonempty hmin hmin' hC.card_vertexBoundary_le hC.card_le hB.compl_nonempty
      hB.card_vertexBoundary_le (by rwa [inter_comm]))

/-- An atom meeting the vertex boundary of an atom `B` lies in the vertex boundary of `B`. -/
private theorem IsAtom.subset_vertexBoundary {κ a : ℕ}
    (hmin : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      κ ≤ #(G.vertexBoundary F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      #(G.vertexBoundary F) ≤ κ → a ≤ #F)
    {B C : Finset V} (hC : G.IsAtom κ a C) (hB : G.IsAtom κ a B) {v : V}
    (hvC : v ∈ C) (hvB : v ∈ G.vertexBoundary B) : C ⊆ G.vertexBoundary B := by
  intro w hw
  by_contra hwN
  by_cases hwB : w ∈ B
  · exact (mem_vertexBoundary.1 hvB).1 (subset_of_inter_nonempty hmin hmin'
      hC.card_vertexBoundary_le hC.card_le hB.compl_nonempty hB.card_vertexBoundary_le
      ⟨w, mem_inter.2 ⟨hw, hwB⟩⟩ hvC)
  · -- Otherwise `C` meets the exterior of `B`, which has at most `κ` boundary vertices.
    have hwf : w ∈ (B ∪ G.vertexBoundary B)ᶜ := mem_compl.2 (mem_union.not.2 (not_or.2 ⟨hwB, hwN⟩))
    have := subset_of_inter_nonempty hmin hmin' hC.card_vertexBoundary_le hC.card_le
      (hB.nonempty.mono (G.subset_compl_compl_union_vertexBoundary B))
      ((card_le_card (G.vertexBoundary_compl_union_vertexBoundary_subset B)).trans
        hB.card_vertexBoundary_le)
      ⟨w, mem_inter.2 ⟨hw, hwf⟩⟩ hvC
    exact (mem_compl.1 this) (mem_union_right _ hvB)

/-- Two disjoint atoms inside a set `D` give `2 a ≤ |D|`. -/
private theorem two_mul_le_of_isAtom {κ a : ℕ}
    (hmin' : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      #(G.vertexBoundary F) ≤ κ → a ≤ #F)
    {B C : Finset V} (hB : G.IsAtom κ a B) (hC : G.IsAtom κ a C)
    (h : ¬(B ∩ C).Nonempty) {D : Finset V} (hBD : B ⊆ D) (hCD : C ⊆ D) : 2 * a ≤ #D := by
  have h1 := card_union_add_card_inter B C
  rw [not_nonempty_iff_eq_empty.1 h, card_empty] at h1
  have h2 := card_le_card (union_subset hBD hCD)
  have h3 := hmin' _ hB.nonempty hB.compl_nonempty hB.card_vertexBoundary_le
  have h4 := hmin' _ hC.nonempty hC.compl_nonempty hC.card_vertexBoundary_le
  omega

/-- **Atoms of vertex-transitive graphs** (Godsil–Royle, Lemma 3.4.3 and Theorem 3.4.4). In a
connected vertex-transitive graph, let `A` be a fragment of least vertex-boundary size `κ`, and
of least size `a` among those. Then `2 a ≤ κ`. -/
private theorem two_mul_card_le_card_vertexBoundary (hG : G.Connected) (hvt : G.IsVertexTransitive)
    {A : Finset V} (hA' : (A ∪ G.vertexBoundary A)ᶜ.Nonempty)
    (hmin : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      #(G.vertexBoundary A) ≤ #(G.vertexBoundary F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (F ∪ G.vertexBoundary F)ᶜ.Nonempty →
      #(G.vertexBoundary F) ≤ #(G.vertexBoundary A) → #A ≤ #F) :
    2 * #A ≤ #(G.vertexBoundary A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hAatom : G.IsAtom #(G.vertexBoundary A) #A A := ⟨hA, hA', le_rfl, le_rfl⟩
  -- The images of `A` under automorphisms are atoms covering all vertices.
  have hcover (v : V) : ∃ C, G.IsAtom #(G.vertexBoundary A) #A C ∧ v ∈ C := by
    obtain ⟨x₀, hx₀⟩ := hA
    obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.1 hvt x₀ v
    refine ⟨A.image φ, ⟨image_nonempty.2 ⟨x₀, hx₀⟩,
      let ⟨z, hz⟩ := hA'
      ⟨φ z, by simpa [φ.vertexBoundary_image, φ.injective.mem_finset_image] using hz⟩,
      by rw [φ.vertexBoundary_image, card_image_of_injective _ φ.injective],
      by rw [card_image_of_injective _ φ.injective]⟩, mem_image_of_mem _ hx₀⟩
  -- Some vertex `s` is a neighbour of `A`; let `B` be the atom through `s`.
  have hAuniv : A ≠ univ := fun h ↦
    let ⟨z, hz⟩ := hA'; (mem_compl.1 hz) (mem_union_left _ (h ▸ mem_univ z))
  obtain ⟨⟨x, s⟩, hxs⟩ := hG.preconnected.edgeBoundary_nonempty hA hAuniv
  rw [mk_mem_edgeBoundary] at hxs
  have hs : s ∈ G.vertexBoundary A := mem_vertexBoundary.2 ⟨hxs.2.1, x, hxs.1, hxs.2.2⟩
  obtain ⟨B, hB, hsB⟩ := hcover s
  have hBA := hB.subset_vertexBoundary hmin hmin' hAatom hsB hs
  by_cases hcase : G.vertexBoundary A ⊆ B
  · -- `∂A = B`. Then `∂B` contains `A` and an atom through a vertex of the exterior of `A`.
    have hBeq : B = G.vertexBoundary A := subset_antisymm hBA hcase
    have hxB : x ∈ G.vertexBoundary B :=
      mem_vertexBoundary.2 ⟨fun h ↦ (mem_vertexBoundary.1 (hBeq ▸ h)).1 hxs.1, s, hsB, hxs.2.2.symm⟩
    have hAB := hAatom.subset_vertexBoundary hmin hmin' hB hxs.1 hxB
    have hfaru : (A ∪ G.vertexBoundary A)ᶜ ≠ univ := fun h ↦
      (mem_compl.1 (h ▸ mem_univ x)) (mem_union_left _ hxs.1)
    obtain ⟨⟨z, w⟩, hzw⟩ := hG.preconnected.edgeBoundary_nonempty hA' hfaru
    rw [mk_mem_edgeBoundary] at hzw
    have hwB : w ∈ B := by
      rw [hBeq]; by_contra h
      exact hzw.2.1 (mem_compl.2 (mem_union.not.2 (not_or.2
        ⟨fun hwA ↦ (mem_compl.1 hzw.1)
          (mem_union.2 (mem_or_mem_vertexBoundary hwA hzw.2.2.symm)), h⟩)))
    have hzB : z ∈ G.vertexBoundary B := mem_vertexBoundary.2
      ⟨fun h ↦ (mem_compl.1 hzw.1) (mem_union_right _ (hBeq ▸ h)), w, hwB, hzw.2.2.symm⟩
    obtain ⟨C, hC, hzC⟩ := hcover z
    have hCB := hC.subset_vertexBoundary hmin hmin' hB hzC hzB
    have hAC : ¬(A ∩ C).Nonempty := fun h ↦
      (mem_compl.1 hzw.1) (mem_union_left _ ((hAatom.eq hmin hmin' hC h) ▸ hzC))
    exact (two_mul_le_of_isAtom hmin' hAatom hC hAC hAB hCB).trans hB.card_vertexBoundary_le
  · -- Otherwise `∂A` contains a second atom, disjoint from `B`.
    obtain ⟨s', hs', hs'B⟩ := not_subset.1 hcase
    obtain ⟨B', hB', hs'B'⟩ := hcover s'
    have hB'A := hB'.subset_vertexBoundary hmin hmin' hAatom hs'B' hs'
    have hBB' : ¬(B ∩ B').Nonempty := fun h ↦ hs'B ((hB.eq hmin hmin' hB' h) ▸ hs'B')
    exact two_mul_le_of_isAtom hmin' hB hB' hBB' hBA hB'A

end Fragment

variable (G)

/-- **Watkins–Mader bound** (Godsil–Royle, Theorem 3.4.2). A connected vertex-transitive
`k`-regular graph on at least three vertices has vertex connectivity at least `2 (k + 1) / 3`. -/
theorem two_mul_succ_le_three_mul_vertexConnectivity_of_isVertexTransitive (hG : G.Connected)
    (hvt : IsVertexTransitive G) {k : ℕ} (hk : G.IsRegularOfDegree k)
    (hV : 3 ≤ Fintype.card V) : (2 * (k + 1) : ℕ∞) ≤ 3 * G.vertexConnectivity := by
  classical
  by_cases hcomplete : G = ⊤
  · -- The complete graph has `k = κ = n - 1`.
    subst hcomplete
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨u⟩ := this
    have hku : k = Fintype.card V - 1 := by
      rw [← hk u]
      convert complete_graph_degree u
    rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card, hku, ← ENat.natCast_one,
      ← ENat.natCast_sub]
    exact_mod_cast (by omega : 2 * (Fintype.card V - 1 + 1) ≤ 3 * (Fintype.card V - 1))
  · -- Otherwise choose an atom `A`: a fragment with fewest boundary vertices, of least size.
    have hcomplete : ¬∀ x y, x ≠ y → G.Adj x y := fun h ↦
      hcomplete (by ext a b; exact ⟨Adj.ne, h a b⟩)
    push Not at hcomplete
    obtain ⟨x, y, hxy, hnadj⟩ := hcomplete
    obtain ⟨A, hA, hAmin⟩ := exists_lexMin
      {F : Finset V | F.Nonempty ∧ (F ∪ G.vertexBoundary F)ᶜ.Nonempty}
      ⟨{x}, by simpa using ⟨y, by simp [hxy.symm, hnadj]⟩⟩
      (fun F ↦ #(G.vertexBoundary F)) card
    simp only [mem_filter, mem_univ, true_and, and_imp] at hA hAmin
    have h2a := two_mul_card_le_card_vertexBoundary hG hvt hA.2
      (fun F hF hF' ↦ (hAmin F hF hF').1) (fun F hF hF' ↦ (hAmin F hF hF').2)
    obtain ⟨x₀, hx₀⟩ := hA.1
    have hdeg := G.degree_add_one_le_card_add_card_vertexBoundary hx₀
    rw [hk x₀] at hdeg
    have : Nonempty V := ⟨x₀⟩
    have hκ := (le_vertexConnectivity_iff_forall_le_card_vertexBoundary (G := G)).2
      ⟨let ⟨_, hz⟩ := hA.2
       card_lt_univ_of_notMem (fun h ↦ (mem_compl.1 hz) (mem_union_right _ h)),
        fun F hF hF' ↦ (hAmin F hF hF').1⟩
    calc (2 * (k + 1) : ℕ∞) ≤ 3 * (#(G.vertexBoundary A) : ℕ∞) := by
          exact_mod_cast (by omega : 2 * (k + 1) ≤ 3 * #(G.vertexBoundary A))
      _ ≤ 3 * G.vertexConnectivity := by gcongr

end SimpleGraph
