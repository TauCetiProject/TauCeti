/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Menger.CutValue
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric
public import TauCeti.Combinatorics.SimpleGraph.Transitive

/-!
# Connectivity of vertex-transitive graphs

A finite connected `k`-regular graph has edge connectivity and vertex connectivity at most `k`.
For vertex-transitive graphs the edge connectivity is exactly `k` (Mader), and the vertex
connectivity is at least `2 (k + 1) / 3` (Watkins, Mader). Both proofs use *atoms*: the
automorphism group permutes the extremal sets of least size, and two of them are equal or
disjoint.

* **Edge atoms.** On a finite vertex type, the edge connectivity is the least size of the edge
  boundary `G.edgeBoundary S` of a nonempty proper vertex set `S`. An edge atom is such an `S` of
  least boundary size, and of least size among those. Submodularity of the cut function
  (`SimpleGraph.isSymmSubmodular_unitCutCapacity`) shows that two edge atoms that meet are equal,
  so every vertex of an edge atom has a neighbour outside it, and a count of the pairs inside and
  leaving the atom bounds its boundary below by `k`.
* **Vertex atoms.** A fragment is a nonempty vertex set `F` some vertex of which is neither in
  `F` nor adjacent to `F`, with the least number of outside neighbours `κ₀`; a vertex atom is a
  fragment of least size `a`. The crossing argument on the three-by-three partitions of two
  fragments shows that an atom meeting a fragment lies in it, so atoms are blocks of
  imprimitivity, the neighbourhood of an atom is a union of atoms, and `2 a ≤ κ₀`. Counting the
  neighbours of a vertex of the atom gives `k + 1 ≤ a + κ₀`, and `κ₀` is at most the vertex
  connectivity, which gives `2 (k + 1) ≤ 3 κ₀`.

## Main results

* `SimpleGraph.le_edgeConnectivity_iff_forall_le_card_edgeBoundary`: on a finite vertex type,
  `k` is at most the edge connectivity exactly when every nonempty proper vertex set has at least
  `k` pairs in its edge boundary.
* `SimpleGraph.Iso.card_edgeBoundary_image`: graph isomorphisms preserve edge boundary sizes.
* `SimpleGraph.IsRegularOfDegree.le_card_edgeBoundary`: in a `k`-regular graph, a nonempty set
  each of whose vertices has a neighbour outside it has at least `k` boundary pairs.
* `SimpleGraph.edgeConnectivity_eq_of_isVertexTransitive`: **Mader's theorem**, a connected
  vertex-transitive `k`-regular graph on at least two vertices has edge connectivity `k`.
* `SimpleGraph.two_mul_succ_le_three_mul_vertexConnectivity`: **the Watkins–Mader bound**, a
  connected vertex-transitive `k`-regular graph on at least three vertices has vertex
  connectivity `κ` with `2 (k + 1) ≤ 3 κ`.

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

/-- In a nonempty finite family, some member minimises `f` and, among the minimisers of `f`,
minimises `g`. -/
private theorem exists_lexMin {α : Type*} (s : Finset α) (hs : s.Nonempty) (f g : α → ℕ) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b ∧ (f b ≤ f a → g a ≤ g b) := by
  obtain ⟨a, ha, h⟩ := s.exists_min_image (fun x ↦ toLex (f x, g x)) hs
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  have := h b hb
  rw [Prod.Lex.toLex_le_toLex] at this
  omega

/-! ### Edge connectivity and edge boundaries -/

section EdgeBoundary

variable [DecidableEq V]

/-- On a finite vertex type, `k` is at most the edge connectivity exactly when every nonempty
proper vertex set has at least `k` pairs in its edge boundary. -/
theorem le_edgeConnectivity_iff_forall_le_card_edgeBoundary {k : ℕ} :
    (k : ℕ∞) ≤ G.edgeConnectivity ↔
      ∀ S : Finset V, S.Nonempty → S ≠ univ → k ≤ #(G.edgeBoundary S) := by
  constructor
  · rintro h S ⟨u, hu⟩ hS
    obtain ⟨v, -, hv⟩ := exists_of_ssubset (ssubset_univ_iff.2 hS)
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    have := h.trans (G.edgeConnectivity_le_edgeReachability u v)
    rw [G.edgeReachability_eq_pairMinimumValue_unitCutCapacity huv, Nat.cast_le] at this
    rw [card_edgeBoundary_eq_unitCutCapacity]
    exact this.trans (TauCeti.TerminalCut.pairMinimumValue_le _ hu hv)
  · intro h
    rw [edgeConnectivity_eq_iInf_edgeReachability]
    refine le_iInf₂ fun u v ↦ ?_
    rcases eq_or_ne u v with rfl | huv
    · simp
    rw [G.edgeReachability_eq_pairMinimumValue_unitCutCapacity huv, Nat.cast_le]
    obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum G.unitCutCapacity
      (disjoint_singleton.mpr huv)
    obtain ⟨hu, hv⟩ := TauCeti.TerminalCut.isAdmissible_singleton.1 hS.admissible
    rw [hS.pairMinimumValue_eq, ← card_edgeBoundary_eq_unitCutCapacity]
    exact h S ⟨u, hu⟩ fun hS ↦ hv (hS ▸ mem_univ v)

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem Iso.mem_image_iff {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (e : G ≃g H) {S : Finset V} {x : W} : x ∈ S.image e ↔ e.symm x ∈ S := by
  classical
  rw [← e.symm.injective.mem_finset_image, image_image]
  simp

/-- An isomorphism of graphs carries the edge boundary of a vertex set onto the edge boundary of
its image. -/
@[simp]
theorem Iso.card_edgeBoundary_image {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) (S : Finset V) :
    #(H.edgeBoundary (S.image e)) = #(G.edgeBoundary S) := by
  have hmem (x : W) : x ∈ S.image e ↔ e.symm x ∈ S := e.mem_image_iff
  refine card_nbij' (fun p ↦ (e.symm p.1, e.symm p.2)) (fun p ↦ (e p.1, e p.2)) ?_ ?_ ?_ ?_ <;>
    rintro ⟨a, b⟩ h <;>
    simp_all [mem_edgeBoundary, ← e.symm.map_adj_iff]

/-- In a `k`-regular finite graph, a nonempty vertex set each of whose vertices has a neighbour
outside it has at least `k` pairs in its edge boundary. -/
theorem IsRegularOfDegree.le_card_edgeBoundary {k : ℕ} (hk : G.IsRegularOfDegree k)
    {A : Finset V} (hA : A.Nonempty) (h : ∀ x ∈ A, ∃ y ∉ A, G.Adj x y) :
    k ≤ #(G.edgeBoundary A) := by
  have h1 := hk.mul_card_eq_card_interedges_add_card_edgeBoundary A
  have h2 : #(G.interedges A A) + #A ≤ #A * #A := by
    have hsub : G.interedges A A ⊆ A.offDiag := fun p hp ↦ by
      rw [mem_interedges_iff] at hp
      exact mem_offDiag.2 ⟨hp.1, hp.2.1, hp.2.2.ne⟩
    have := card_le_card hsub
    rw [offDiag_card] at this
    have := Nat.le_mul_self #A
    omega
  have h3 : #A ≤ #(G.edgeBoundary A) := by
    refine card_le_card_of_surjOn Prod.fst fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact ⟨(x, y), mk_mem_edgeBoundary.2 ⟨hx, hy, hxy⟩, rfl⟩
  have h4 : 1 ≤ #A := hA.card_pos
  by_contra! hlt
  nlinarith

/-- Let `A` be an edge atom: a nonempty proper vertex set with the fewest boundary pairs, and of
least size among such sets. Then a vertex set `B` with as few boundary pairs and as many vertices
as `A` that meets `A` is equal to `A`. -/
private theorem eq_of_isEdgeAtom {A B : Finset V}
    (hmin : ∀ S : Finset V, S.Nonempty → S ≠ univ → #(G.edgeBoundary A) ≤ #(G.edgeBoundary S))
    (hmin' : ∀ S : Finset V, S.Nonempty → S ≠ univ →
      #(G.edgeBoundary S) ≤ #(G.edgeBoundary A) → #A ≤ #S)
    (hA : A.Nonempty) (hA' : A ≠ univ) (hB : #(G.edgeBoundary B) = #(G.edgeBoundary A))
    (hBA : #B = #A) (hAB : (A ∩ B).Nonempty) : A = B := by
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
      (fun S hS hS' ↦ (hAmin S hS hS').2) hA.1 hA.2 (φ.card_edgeBoundary_image A)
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

variable (G) in
/-- The vertices outside `A` with a neighbour in `A`. -/
private def nbhd (A : Finset V) : Finset V := {y | y ∉ A ∧ ∃ x ∈ A, G.Adj x y}

variable (G) in
/-- The vertices outside `A` with no neighbour in `A`. -/
private def far (A : Finset V) : Finset V := {y | y ∉ A ∧ ∀ x ∈ A, ¬G.Adj x y}

private theorem mem_nbhd {A : Finset V} {y : V} :
    y ∈ G.nbhd A ↔ y ∉ A ∧ ∃ x ∈ A, G.Adj x y := by
  simp [nbhd]

private theorem mem_far {A : Finset V} {y : V} :
    y ∈ G.far A ↔ y ∉ A ∧ ∀ x ∈ A, ¬G.Adj x y := by
  simp [far]

private theorem mem_far_iff {A : Finset V} {y : V} : y ∈ G.far A ↔ y ∉ A ∧ y ∉ G.nbhd A := by
  simp only [mem_far, mem_nbhd, not_and, not_exists]
  tauto

/-- The neighbourhood of the far side of `F` lies in the neighbourhood of `F`. -/
private theorem nbhd_far_subset {F : Finset V} : G.nbhd (G.far F) ⊆ G.nbhd F := by
  intro y hy
  obtain ⟨hy, z, hz, hzy⟩ := mem_nbhd.1 hy
  rw [mem_far] at hy hz
  by_cases hyF : y ∈ F
  · exact absurd hzy.symm (hz.2 y hyF)
  · simp only [hyF, not_false_eq_true, true_and, not_forall, not_not] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact mem_nbhd.2 ⟨hyF, x, hx, hxy⟩

private theorem subset_far_far {F : Finset V} : F ⊆ G.far (G.far F) := by
  intro x hx
  refine mem_far.2 ⟨fun h ↦ (mem_far.1 h).1 hx, fun z hz hzx ↦ (mem_far.1 hz).2 x hx hzx.symm⟩

private theorem mem_or_mem_nbhd {A : Finset V} {x y : V} (hx : x ∈ A) (hxy : G.Adj x y) :
    y ∈ A ∨ y ∈ G.nbhd A := by
  by_cases hy : y ∈ A
  · exact .inl hy
  · exact .inr (mem_nbhd.2 ⟨hy, x, hx, hxy⟩)

private theorem notMem_of_mem_far {A : Finset V} {y z : V} (hz : z ∈ G.far A) (hzy : G.Adj z y) :
    y ∉ A :=
  fun hy ↦ (mem_far.1 hz).2 y hy hzy.symm

private theorem notMem_nbhd_self {A : Finset V} {y : V} (hy : y ∈ G.nbhd A) : y ∉ A :=
  (mem_nbhd.1 hy).1

/-- The neighbourhood of `B ∩ F` lies in the cells of the partitions `B, N(B), far B` and
`F, N(F), far F` adjacent to `B ∩ F`. -/
private theorem nbhd_inter_subset {B F : Finset V} :
    G.nbhd (B ∩ F) ⊆ B ∩ G.nbhd F ∪ G.nbhd B ∩ F ∪ G.nbhd B ∩ G.nbhd F := by
  intro y hy
  obtain ⟨hy, x, hx, hxy⟩ := mem_nbhd.1 hy
  rw [mem_inter] at hx hy
  have h1 := mem_or_mem_nbhd hx.1 hxy
  have h2 := mem_or_mem_nbhd hx.2 hxy
  simp only [mem_union, mem_inter]
  tauto

/-- The neighbourhood of `far B ∩ far F` lies in the cells of the partitions `B, N(B), far B` and
`F, N(F), far F` adjacent to `far B ∩ far F`. -/
private theorem nbhd_far_inter_subset {B F : Finset V} :
    G.nbhd (G.far B ∩ G.far F) ⊆
      G.far B ∩ G.nbhd F ∪ G.nbhd B ∩ G.far F ∪ G.nbhd B ∩ G.nbhd F := by
  intro y hy
  obtain ⟨hy, z, hz, hzy⟩ := mem_nbhd.1 hy
  rw [mem_inter] at hz hy
  have h1 := notMem_of_mem_far hz.1 hzy
  have h2 := notMem_of_mem_far hz.2 hzy
  simp only [mem_union, mem_inter, mem_far_iff] at hy ⊢
  tauto

private theorem card_eq_sum_ite (P : Finset V) : #P = ∑ v, if v ∈ P then 1 else 0 := by
  simp

/-- Counting the cells of the partitions `B, N(B), far B` and `F, N(F), far F`: the two corners
around `B ∩ F` and around `far B ∩ far F` have together at most `|N(B)| + |N(F)|` vertices. -/
private theorem card_corner_add_card_corner_le {B F : Finset V} :
    #(B ∩ G.nbhd F ∪ G.nbhd B ∩ F ∪ G.nbhd B ∩ G.nbhd F) +
      #(G.far B ∩ G.nbhd F ∪ G.nbhd B ∩ G.far F ∪ G.nbhd B ∩ G.nbhd F) ≤
      #(G.nbhd B) + #(G.nbhd F) := by
  simp only [card_eq_sum_ite, ← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  have h1 : v ∈ G.nbhd B → v ∉ B := notMem_nbhd_self
  have h2 : v ∈ G.nbhd F → v ∉ F := notMem_nbhd_self
  simp only [mem_union, mem_inter, mem_far_iff]
  by_cases hB : v ∈ B <;> by_cases hS : v ∈ G.nbhd B <;> by_cases hF : v ∈ F <;>
    by_cases hT : v ∈ G.nbhd F <;> simp_all

/-- Counting the cells of the partitions `B, N(B), far B` and `F, N(F), far F`: the corner around
`B ∩ F`, the far side of `F` and `B ∩ F` have together as many vertices as `N(B)`, `B` and
`far B ∩ far F`. -/
private theorem card_corner_add_card_far_add_card_inter {B F : Finset V} :
    #(B ∩ G.nbhd F ∪ G.nbhd B ∩ F ∪ G.nbhd B ∩ G.nbhd F) + #(G.far F) + #(B ∩ F) ≤
      #(G.nbhd B) + #B + #(G.far B ∩ G.far F) := by
  simp only [card_eq_sum_ite, ← sum_add_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  have h1 : v ∈ G.nbhd B → v ∉ B := notMem_nbhd_self
  have h2 : v ∈ G.nbhd F → v ∉ F := notMem_nbhd_self
  simp only [mem_union, mem_inter, mem_far_iff]
  by_cases hB : v ∈ B <;> by_cases hS : v ∈ G.nbhd B <;> by_cases hF : v ∈ F <;>
    by_cases hT : v ∈ G.nbhd F <;> simp_all

/-- **The crossing lemma for fragments.** Let `κ` be the least size of `N(F)` over the nonempty
`F` with nonempty far side, and `a` the least size of such an `F` with `|N(F)| ≤ κ`. If `B` is an
atom (`|N(B)| ≤ κ`, `|B| ≤ a`) meeting a set `F` with nonempty far side and `|N(F)| ≤ κ`, then
`B ⊆ F`. -/
private theorem subset_of_inter_nonempty {κ a : ℕ}
    (hmin : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → κ ≤ #(G.nbhd F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → #(G.nbhd F) ≤ κ → a ≤ #F)
    {B F : Finset V} (hBκ : #(G.nbhd B) ≤ κ) (hBa : #B ≤ a) (hF : F.Nonempty)
    (hF' : (G.far F).Nonempty) (hFκ : #(G.nbhd F) ≤ κ) (hBF : (B ∩ F).Nonempty) : B ⊆ F := by
  -- `B ∩ F` has the far side of `F` in its far side.
  have hXfar : (G.far (B ∩ F)).Nonempty := by
    obtain ⟨z, hz⟩ := hF'
    exact ⟨z, mem_far.2 ⟨fun h ↦ (mem_far.1 hz).1 (mem_inter.1 h).2,
      fun x hx ↦ (mem_far.1 hz).2 x (mem_inter.1 hx).2⟩⟩
  have hX := hmin _ hBF hXfar
  have hcX := card_le_card (nbhd_inter_subset (G := G) (B := B) (F := F))
  -- The far side of `F` is a competitor, so it has at least `a` vertices.
  have hfarF : a ≤ #(G.far F) :=
    hmin' _ hF' (hF.mono subset_far_far) ((card_le_card nbhd_far_subset).trans hFκ)
  have h4 := card_corner_add_card_far_add_card_inter (G := G) (B := B) (F := F)
  -- Hence `far B ∩ far F` is at least as large as `B ∩ F`, so it is nonempty.
  have hY : (G.far B ∩ G.far F).Nonempty := by
    rw [← card_pos]
    have := hBF.card_pos
    omega
  have hYfar : (G.far (G.far B ∩ G.far F)).Nonempty := by
    obtain ⟨x, hx⟩ := hBF
    have hxB := (mem_inter.1 hx).1
    exact ⟨x, mem_far.2 ⟨fun h ↦ (mem_far.1 (mem_inter.1 h).1).1 hxB,
      fun y hy hyx ↦ (mem_far.1 (mem_inter.1 hy).1).2 x hxB hyx.symm⟩⟩
  have hY' := hmin _ hY hYfar
  have hcY := card_le_card (nbhd_far_inter_subset (G := G) (B := B) (F := F))
  have h3 := card_corner_add_card_corner_le (G := G) (B := B) (F := F)
  -- So `|N(B ∩ F)| ≤ κ`, and `B ∩ F` is a competitor contained in the atom `B`.
  have hX' := hmin' _ hBF hXfar (by omega)
  exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega))

private theorem nbhd_image (φ : G ≃g G) (A : Finset V) :
    G.nbhd (A.image φ) = (G.nbhd A).image φ := by
  ext y
  simp only [φ.mem_image_iff, mem_nbhd]
  constructor
  · rintro ⟨h, x, hx, hxy⟩
    exact ⟨h, φ.symm x, hx, φ.symm.map_adj_iff.2 hxy⟩
  · rintro ⟨h, x, hx, hxy⟩
    exact ⟨h, φ x, by simpa using hx, by simpa using φ.map_adj_iff.2 hxy⟩

private theorem far_image (φ : G ≃g G) (A : Finset V) :
    G.far (A.image φ) = (G.far A).image φ := by
  ext y
  simp only [mem_far_iff, nbhd_image, φ.mem_image_iff]

/-- If every nonempty vertex set `F` with a nonempty far side has at least `κ` neighbours outside
it, and there are more than `κ` vertices, then `G` is `κ`-vertex-connected. -/
private theorem le_vertexConnectivity {κ : ℕ} (hcard : κ + 1 ≤ Fintype.card V)
    (hmin : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → κ ≤ #(G.nbhd F)) :
    (κ : ℕ∞) ≤ G.vertexConnectivity := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [← isVertexConnected_iff_le_vertexConnectivity]
  refine isVertexConnected_def.2
    ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard,
      fun u v ↦ isVertexReachable_def.2 fun s hs hu hv ↦ ?_⟩
  by_contra hnr
  -- The component `F` of `u` after deleting `s` has its neighbourhood in `s` and misses `v`.
  let F : Finset V := {x | ∃ hx : x ∉ s, (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
  have hsub : G.nbhd F ⊆ s.toFinset := by
    intro y hy
    obtain ⟨hyF, x, hxF, hxy⟩ := mem_nbhd.1 hy
    rw [Set.mem_toFinset]
    by_contra hys
    obtain ⟨hxs, hr⟩ : ∃ hx : x ∉ s, (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
      simpa [F] using hxF
    exact hyF (by
      simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨hys, hr.trans (Adj.reachable (by simpa using hxy))⟩)
  have hvfar : v ∈ G.far F := by
    refine mem_far_iff.2 ⟨fun h ↦ hnr ?_, fun h ↦ hv (Set.mem_toFinset.1 (hsub h))⟩
    obtain ⟨_, h⟩ : ∃ hx : v ∉ s, (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hx⟩ := by
      simpa [F] using h
    exact h
  have h1 := hmin F ⟨u, by simp [F, hu]⟩ ⟨v, hvfar⟩
  have h2 := card_le_card hsub
  rw [Set.encard_eq_coe_toFinset_card] at hs
  have h3 : (#s.toFinset : ℕ∞) < κ := hs
  norm_cast at h3
  omega

/-- A nonempty set `A` with nonempty far side has fewer than `n - 1` neighbours, `n` being the
number of vertices: `A`, its neighbourhood and its far side are disjoint. -/
private theorem card_nbhd_add_one_le {A : Finset V} (hA : A.Nonempty) (hA' : (G.far A).Nonempty) :
    #(G.nbhd A) + 1 ≤ Fintype.card V := by
  obtain ⟨z, hz⟩ := hA'
  have h1 : A ∪ G.nbhd A ⊆ univ.erase z := fun v hv ↦ by
    refine mem_erase.2 ⟨fun h ↦ ?_, mem_univ v⟩
    subst h
    rcases mem_union.1 hv with h | h
    exacts [(mem_far_iff.1 hz).1 h, (mem_far_iff.1 hz).2 h]
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_univ z), card_univ,
    card_union_of_disjoint (disjoint_right.2 fun _ ↦ notMem_nbhd_self)] at h2
  have := hA.card_pos
  omega

/-- A vertex of `A` has its neighbours in `A` and in the neighbourhood of `A`. -/
private theorem degree_add_one_le {A : Finset V} {x : V} (hx : x ∈ A) :
    G.degree x + 1 ≤ #A + #(G.nbhd A) := by
  have hsub : G.neighborFinset x ⊆ A.erase x ∪ G.nbhd A := fun y hy ↦ by
    rw [mem_neighborFinset] at hy
    rcases mem_or_mem_nbhd hx hy with h | h
    · exact mem_union_left _ (mem_erase.2 ⟨hy.ne', h⟩)
    · exact mem_union_right _ h
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree, card_erase_of_mem hx] at h1
  have := card_pos.2 ⟨x, hx⟩
  omega

variable (G) in
/-- An atom for the thresholds `κ` and `a`: a nonempty vertex set with nonempty far side, at
most `κ` neighbours and at most `a` vertices. -/
private structure IsAtom (κ a : ℕ) (C : Finset V) : Prop where
  nonempty : C.Nonempty
  far_nonempty : (G.far C).Nonempty
  card_nbhd_le : #(G.nbhd C) ≤ κ
  card_le : #C ≤ a

/-- Two atoms that meet are equal. -/
private theorem IsAtom.eq {κ a : ℕ}
    (hmin : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → κ ≤ #(G.nbhd F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → #(G.nbhd F) ≤ κ → a ≤ #F)
    {B C : Finset V} (hB : G.IsAtom κ a B) (hC : G.IsAtom κ a C) (h : (B ∩ C).Nonempty) :
    B = C :=
  subset_antisymm
    (subset_of_inter_nonempty hmin hmin' hB.card_nbhd_le hB.card_le hC.nonempty hC.far_nonempty
      hC.card_nbhd_le h)
    (subset_of_inter_nonempty hmin hmin' hC.card_nbhd_le hC.card_le hB.nonempty hB.far_nonempty
      hB.card_nbhd_le (by rwa [inter_comm]))

/-- An atom meeting the neighbourhood of an atom `B` lies in the neighbourhood of `B`. -/
private theorem IsAtom.subset_nbhd {κ a : ℕ}
    (hmin : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → κ ≤ #(G.nbhd F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → #(G.nbhd F) ≤ κ → a ≤ #F)
    {B C : Finset V} (hC : G.IsAtom κ a C) (hB : G.IsAtom κ a B) {v : V}
    (hvC : v ∈ C) (hvB : v ∈ G.nbhd B) : C ⊆ G.nbhd B := by
  intro w hw
  by_contra hwN
  by_cases hwB : w ∈ B
  · exact notMem_nbhd_self hvB (subset_of_inter_nonempty hmin hmin' hC.card_nbhd_le hC.card_le
      hB.nonempty hB.far_nonempty hB.card_nbhd_le ⟨w, mem_inter.2 ⟨hw, hwB⟩⟩ hvC)
  · -- Otherwise `C` meets the far side of `B`, which has at most `κ` neighbours.
    have hwf : w ∈ G.far B := mem_far_iff.2 ⟨hwB, hwN⟩
    have := subset_of_inter_nonempty hmin hmin' hC.card_nbhd_le hC.card_le ⟨w, hwf⟩
      (hB.nonempty.mono subset_far_far) ((card_le_card nbhd_far_subset).trans hB.card_nbhd_le)
      ⟨w, mem_inter.2 ⟨hw, hwf⟩⟩ hvC
    exact (mem_far_iff.1 this).2 hvB

/-- Two disjoint atoms inside a set `D` give `2 a ≤ |D|`. -/
private theorem two_mul_le_of_isAtom {κ a : ℕ}
    (hmin' : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → #(G.nbhd F) ≤ κ → a ≤ #F)
    {B C : Finset V} (hB : G.IsAtom κ a B) (hC : G.IsAtom κ a C)
    (h : ¬(B ∩ C).Nonempty) {D : Finset V} (hBD : B ⊆ D) (hCD : C ⊆ D) : 2 * a ≤ #D := by
  have h1 := card_union_add_card_inter B C
  rw [not_nonempty_iff_eq_empty.1 h, card_empty] at h1
  have h2 := card_le_card (union_subset hBD hCD)
  have h3 := hmin' _ hB.nonempty hB.far_nonempty hB.card_nbhd_le
  have h4 := hmin' _ hC.nonempty hC.far_nonempty hC.card_nbhd_le
  omega

/-- **Atoms of vertex-transitive graphs** (Godsil–Royle, Lemma 3.4.3 and Theorem 3.4.4). In a
connected vertex-transitive graph, let `A` be a fragment of least neighbourhood size `κ`, and of
least size `a` among those. Then `2 a ≤ κ`. -/
private theorem two_mul_card_le_card_nbhd (hG : G.Connected) (hvt : G.IsVertexTransitive)
    {A : Finset V} (hA : A.Nonempty) (hA' : (G.far A).Nonempty)
    (hmin : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty → #(G.nbhd A) ≤ #(G.nbhd F))
    (hmin' : ∀ F : Finset V, F.Nonempty → (G.far F).Nonempty →
      #(G.nbhd F) ≤ #(G.nbhd A) → #A ≤ #F) :
    2 * #A ≤ #(G.nbhd A) := by
  have hAatom : G.IsAtom #(G.nbhd A) #A A := ⟨hA, hA', le_rfl, le_rfl⟩
  -- The images of `A` under automorphisms are atoms covering all vertices.
  have hcover (v : V) : ∃ C, G.IsAtom #(G.nbhd A) #A C ∧ v ∈ C := by
    obtain ⟨x₀, hx₀⟩ := hA
    obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.1 hvt x₀ v
    refine ⟨A.image φ, ⟨image_nonempty.2 ⟨x₀, hx₀⟩, ?_, ?_, ?_⟩, mem_image_of_mem _ hx₀⟩
    · rw [far_image]
      exact image_nonempty.2 hA'
    · rw [nbhd_image, card_image_of_injective _ φ.injective]
    · rw [card_image_of_injective _ φ.injective]
  -- Some vertex `s` is a neighbour of `A`; let `B` be the atom through `s`.
  have hAuniv : A ≠ univ := fun h ↦ by
    obtain ⟨z, hz⟩ := hA'
    exact (mem_far.1 hz).1 (h ▸ mem_univ z)
  obtain ⟨⟨x, s⟩, hxs⟩ := hG.preconnected.edgeBoundary_nonempty hA hAuniv
  rw [mk_mem_edgeBoundary] at hxs
  have hs : s ∈ G.nbhd A := mem_nbhd.2 ⟨hxs.2.1, x, hxs.1, hxs.2.2⟩
  obtain ⟨B, hB, hsB⟩ := hcover s
  have hBA := hB.subset_nbhd hmin hmin' hAatom hsB hs
  by_cases hcase : G.nbhd A ⊆ B
  · -- `N(A) = B`. Then `N(B)` contains `A` and an atom through a vertex of the far side of `A`.
    have hBeq : B = G.nbhd A := subset_antisymm hBA hcase
    have hxB : x ∈ G.nbhd B :=
      mem_nbhd.2 ⟨fun h ↦ notMem_nbhd_self (hBeq ▸ h) hxs.1, s, hsB, hxs.2.2.symm⟩
    have hAB := hAatom.subset_nbhd hmin hmin' hB hxs.1 hxB
    have hfaru : G.far A ≠ univ := fun h ↦ (mem_far.1 (h ▸ mem_univ x)).1 hxs.1
    obtain ⟨⟨z, w⟩, hzw⟩ := hG.preconnected.edgeBoundary_nonempty hA' hfaru
    rw [mk_mem_edgeBoundary] at hzw
    have hwB : w ∈ B := by
      rw [hBeq]
      by_contra h
      exact hzw.2.1 (mem_far_iff.2 ⟨notMem_of_mem_far hzw.1 hzw.2.2, h⟩)
    have hzB : z ∈ G.nbhd B :=
      mem_nbhd.2 ⟨fun h ↦ (mem_far_iff.1 hzw.1).2 (hBeq ▸ h), w, hwB, hzw.2.2.symm⟩
    obtain ⟨C, hC, hzC⟩ := hcover z
    have hCB := hC.subset_nbhd hmin hmin' hB hzC hzB
    have hAC : ¬(A ∩ C).Nonempty := fun h ↦
      (mem_far.1 hzw.1).1 ((hAatom.eq hmin hmin' hC h) ▸ hzC)
    exact (two_mul_le_of_isAtom hmin' hAatom hC hAC hAB hCB).trans hB.card_nbhd_le
  · -- Otherwise `N(A)` contains a second atom, disjoint from `B`.
    obtain ⟨s', hs', hs'B⟩ := not_subset.1 hcase
    obtain ⟨B', hB', hs'B'⟩ := hcover s'
    have hB'A := hB'.subset_nbhd hmin hmin' hAatom hs'B' hs'
    have hBB' : ¬(B ∩ B').Nonempty := fun h ↦ hs'B ((hB.eq hmin hmin' hB' h) ▸ hs'B')
    exact two_mul_le_of_isAtom hmin' hB hB' hBB' hBA hB'A

end Fragment

variable (G)

/-- **Watkins–Mader bound** (Godsil–Royle, Theorem 3.4.2). A connected vertex-transitive
`k`-regular graph on at least three vertices has vertex connectivity at least `2 (k + 1) / 3`. -/
theorem two_mul_succ_le_three_mul_vertexConnectivity (hG : G.Connected)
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
  · -- Otherwise choose an atom `A`: a fragment with fewest neighbours, of least size.
    have hcomplete : ¬∀ x y, x ≠ y → G.Adj x y := fun h ↦
      hcomplete (by ext a b; exact ⟨Adj.ne, h a b⟩)
    push Not at hcomplete
    obtain ⟨x, y, hxy, hnadj⟩ := hcomplete
    obtain ⟨A, hA, hAmin⟩ := exists_lexMin {F : Finset V | F.Nonempty ∧ (G.far F).Nonempty}
      ⟨{x}, by simpa using ⟨y, mem_far.2 ⟨by simpa using hxy.symm, by simpa using hnadj⟩⟩⟩
      (fun F ↦ #(G.nbhd F)) card
    simp only [mem_filter, mem_univ, true_and, and_imp] at hA hAmin
    have h2a := two_mul_card_le_card_nbhd hG hvt hA.1 hA.2 (fun F hF hF' ↦ (hAmin F hF hF').1)
      (fun F hF hF' ↦ (hAmin F hF hF').2)
    obtain ⟨x₀, hx₀⟩ := hA.1
    have hdeg := degree_add_one_le (G := G) hx₀
    rw [hk x₀] at hdeg
    have hκ := le_vertexConnectivity (card_nbhd_add_one_le hA.1 hA.2)
      fun F hF hF' ↦ (hAmin F hF hF').1
    calc (2 * (k + 1) : ℕ∞) = ((2 * (k + 1) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ((3 * #(G.nbhd A) : ℕ) : ℕ∞) := by exact_mod_cast (by omega)
      _ = 3 * (#(G.nbhd A) : ℕ∞) := by push_cast; rfl
      _ ≤ 3 * G.vertexConnectivity := by gcongr

end SimpleGraph
