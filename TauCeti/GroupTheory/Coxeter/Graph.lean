/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Artin
public import TauCeti.GroupTheory.Coxeter.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The simply laced Artin presentation of a graph

A simple graph determines the Coxeter matrix with diagonal entries `1`,
adjacent entries `3` and distinct nonadjacent entries `2`. A family of group
elements satisfying the graph's commuting and length-three braid relations
extends to its Artin group by the existing Artin-Tits universal property.

The rank-two entries specify the two types of alternating-word relators.

Conversely, a Coxeter matrix `M` determines its *Coxeter graph* `CoxeterMatrix.graph`, joining two
distinct indices exactly when their entry is not `2`, that is, when the corresponding simple
reflections do not commute. Entries `0`, which encode infinite order, are edges too. This forgets
the edge labels, and on simply laced matrices it inverts the first construction
(`SimpleGraph.graph_coxeterMatrix`). Simple reflections whose indices are not adjacent in the
Coxeter graph commute (`CoxeterSystem.commute_simple_of_not_adj`), indices in distinct connected
components of the Coxeter graph have entry `2` (`CoxeterMatrix.eq_two_of_connectedComponentMk_ne`),
and the Coxeter graph of the restriction of `M` to a set of indices is the induced graph
(`CoxeterMatrix.graph_restrict`), which is connected for a connected component
(`CoxeterMatrix.connected_graph_restrict_supp`).

The two constructions are compatible with symmetries: a graph isomorphism preserves the simply
laced Coxeter matrix (`SimpleGraph.Iso.coxeterMatrix_apply`), and a bijection of index types
carrying one Coxeter matrix to another is an isomorphism of their Coxeter graphs
(`CoxeterMatrix.graphIso`).

For the standard matrices B, F₄, H₃ and H₄ we give the labels of consecutive pairs
in path order (Davis, *The Geometry and Topology of Coxeter Groups*, Table 6.1).
The graphs of A, B, F₄, H₃ and H₄ are paths in index order. The dihedral graph
is a single edge except at Mathlib parameter zero, when the two generators commute.
-/

public section
noncomputable section

namespace SimpleGraph

open TauCeti

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- The simply laced Coxeter matrix associated to a graph. -/
def coxeterMatrix : CoxeterMatrix V := by
  classical
  exact
    { M := fun i j ↦ if i = j then 1 else if G.Adj i j then 3 else 2
      isSymm := by
        unfold Matrix.IsSymm
        ext i j
        dsimp only [Matrix.transpose]
        by_cases hij : i = j
        · subst j
          simp
        · by_cases h : G.Adj i j
          · simp [hij, Ne.symm hij, h, h.symm]
          · have hji : ¬ G.Adj j i := fun h' ↦ h h'.symm
            simp [hij, Ne.symm hij, h, hji]
      diagonal := by simp
      off_diagonal := by
        intro i j hij
        simp only [ite_eq_right hij]
        split_ifs <;> decide }

/-- Adjacent vertices give the three-letter Artin braid relation. -/
@[simp]
theorem coxeterMatrix_apply_of_adj {i j : V} (h : G.Adj i j) :
    G.coxeterMatrix i j = 3 := by
  classical
  simp [coxeterMatrix, h.ne, h]

/-- Distinct nonadjacent vertices give the commuting Artin relation. -/
@[simp]
theorem coxeterMatrix_apply_of_not_adj {i j : V} (hij : i ≠ j) (h : ¬ G.Adj i j) :
    G.coxeterMatrix i j = 2 := by
  classical
  simp [coxeterMatrix, hij, h]

/-- Every entry of the graph Coxeter matrix is at most three. -/
theorem coxeterMatrix_le_three (i j : V) : G.coxeterMatrix i j ≤ 3 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [CoxeterMatrix.diagonal]
    decide
  by_cases h : G.Adj i j
  · exact (G.coxeterMatrix_apply_of_adj h).le
  rw [G.coxeterMatrix_apply_of_not_adj hij h]
  decide

/-- **A graph isomorphism preserves the simply laced Coxeter matrix**: the entry at the images of
two vertices is the entry at the vertices. So a graph automorphism is a diagram automorphism of the
Coxeter matrix of the graph. -/
@[simp]
theorem Iso.coxeterMatrix_apply {V' : Type*} {H : SimpleGraph V'} (φ : G ≃g H) (i j : V) :
    H.coxeterMatrix (φ i) (φ j) = G.coxeterMatrix i j := by
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases h : G.Adj i j
    · rw [coxeterMatrix_apply_of_adj _ h, coxeterMatrix_apply_of_adj _ (φ.map_adj_iff.mpr h)]
    · rw [coxeterMatrix_apply_of_not_adj _ hij h,
        coxeterMatrix_apply_of_not_adj _ (φ.injective.ne hij) (mt φ.map_adj_iff.mp h)]

universe v
variable {H : Type v} [Group H]

/-- A graph-braid family of group elements extends to the graph's Artin group. -/
def artinGroupLift (f : V → H)
    (commute : ∀ {i j}, i ≠ j → ¬ G.Adj i j → f i * f j = f j * f i)
    (braid : ∀ {i j}, G.Adj i j → f i * f j * f i = f j * f i * f j) :
    ArtinGroup G.coxeterMatrix →* H :=
  ArtinGroup.lift G.coxeterMatrix ⟨f, (ArtinGroup.isLiftable_iff G.coxeterMatrix f).2 fun i j ↦ by
    by_cases hij : i = j
    · subst j
      rfl
    · by_cases h : G.Adj i j
      · simpa only [CoxeterSystem.braidWord, G.coxeterMatrix_apply_of_adj h,
          G.coxeterMatrix_apply_of_adj h.symm, prod_map_alternatingWord_three] using
          (braid h).symm
      · have hji : ¬ G.Adj j i := fun h' ↦ h h'.symm
        simpa only [CoxeterSystem.braidWord, G.coxeterMatrix_apply_of_not_adj hij h,
          G.coxeterMatrix_apply_of_not_adj (Ne.symm hij) hji, prod_map_alternatingWord_two] using
          commute hij h⟩

/-- The graph-presentation extension sends each standard generator to its supplied element. -/
@[simp]
theorem artinGroupLift_gen (f : V → H) (commute braid) (i : V) :
    artinGroupLift G f commute braid (ArtinGroup.gen G.coxeterMatrix i) = f i :=
  ArtinGroup.lift_apply_gen _ _ i

end SimpleGraph

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The **Coxeter graph** of a Coxeter matrix: two distinct indices are adjacent exactly when their
entry is not `2`, so that nonadjacent simple reflections commute. The edge labels `M i j` are
forgotten. -/
def graph : SimpleGraph B where
  Adj i j := i ≠ j ∧ M i j ≠ 2
  symm := ⟨fun i j h ↦ ⟨h.1.symm, M.symmetric i j ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem graph_adj {i j : B} : M.graph.Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := Iff.rfl

/-- Adjacency in the Coxeter graph is decided by the matrix entry alone: off-diagonal entries are
never `1`, so `i ≠ j` holds exactly when `M i j ≠ 1`. -/
instance : DecidableRel M.graph.Adj := fun i j ↦
  decidable_of_iff (M i j ≠ 1 ∧ M i j ≠ 2) <| .trans
    (and_congr_left' ⟨fun h ↦ by rintro rfl; exact h (M.diagonal i), M.off_diagonal i j⟩)
    M.graph_adj.symm

/-- A bijection `e : B ≃ B'` of index types carrying the Coxeter matrix `M` to `M'`,
`M' (e i) (e i') = M i i'`, is an isomorphism of Coxeter graphs. For `M' = M`, this is the graph
automorphism underlying a diagram automorphism of `M`. -/
def graphIso {B' : Type*} {M' : CoxeterMatrix B'} (e : B ≃ B')
    (he : ∀ i i', M' (e i) (e i') = M i i') : M.graph ≃g M'.graph where
  toEquiv := e
  map_rel_iff' {i i'} := by
    rw [graph_adj, graph_adj, ne_eq, ne_eq, e.injective.eq_iff, he]

@[simp]
theorem graphIso_apply {B' : Type*} {M' : CoxeterMatrix B'} (e : B ≃ B')
    (he : ∀ i i', M' (e i) (e i') = M i i') (i : B) : M.graphIso e he i = e i :=
  (rfl)

@[simp]
theorem graphIso_symm_apply {B' : Type*} {M' : CoxeterMatrix B'} (e : B ≃ B')
    (he : ∀ i i', M' (e i) (e i') = M i i') (i : B') : (M.graphIso e he).symm i = e.symm i :=
  (rfl)

/-- Indices in distinct connected components of the Coxeter graph have Coxeter matrix entry `2`:
their simple reflections commute. -/
theorem eq_two_of_connectedComponentMk_ne {i j : B}
    (h : M.graph.connectedComponentMk i ≠ M.graph.connectedComponentMk j) : M i j = 2 := by
  by_contra hij
  refine h ?_
  by_cases hne : i = j
  · rw [hne]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (M.graph_adj.mpr ⟨hne, hij⟩)

/-- **The Coxeter graph of a restriction is the induced graph** on the chosen indices. -/
theorem graph_restrict (J : Set B) : (M.restrict J).graph = M.graph.induce J := by
  ext i j
  simp [Subtype.coe_injective.ne_iff]

/-- **The restriction to a connected component of the Coxeter graph has connected Coxeter
graph.** -/
theorem connected_graph_restrict_supp (K : M.graph.ConnectedComponent) :
    (M.restrict K.supp).graph.Connected := by
  rw [graph_restrict]
  exact K.connected_toSimpleGraph

open SimpleGraph

/-- The graph of A is the path in index order. -/
@[simp] theorem graph_A (n : ℕ) : (CoxeterMatrix.A n).graph = pathGraph n := by
  ext i j
  rw [graph_adj, pathGraph_adj, TauCeti.coxeterMatrixA_apply]
  split_ifs <;> omega

/-- The graph of B is the path in index order. -/
@[simp] theorem graph_B (n : ℕ) : (CoxeterMatrix.B n).graph = pathGraph n := by
  ext i j
  rw [graph_adj, pathGraph_adj]
  simp only [CoxeterMatrix.B, Matrix.of_apply]
  split_ifs <;> omega

/-- In B only the last edge is labelled four. -/
theorem B_apply_of_adj {n : ℕ} {i j : Fin n} (h : (pathGraph n).Adj i j) :
    CoxeterMatrix.B n i j = if i.val + 1 = n ∨ j.val + 1 = n then 4 else 3 := by
  have hij := h.ne
  rw [pathGraph_adj] at h
  simp only [CoxeterMatrix.B, Matrix.of_apply, ite_eq_right hij]
  split_ifs <;> omega

/-- The graph of F₄ is the path in index order. -/
@[simp] theorem graph_F₄ : CoxeterMatrix.F₄.graph = pathGraph 4 := by
  ext i j
  rw [graph_adj, pathGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- The central edge of F₄ has label four and the outer edges have label three. -/
theorem F₄_apply_of_adj {i j : Fin 4} (h : (pathGraph 4).Adj i j) :
    CoxeterMatrix.F₄ i j = if i.val + j.val = 3 then 4 else 3 := by
  rw [pathGraph_adj] at h
  revert h
  fin_cases i <;> fin_cases j <;> decide

/-- The graph of H₃ is the path in index order. -/
@[simp] theorem graph_H₃ : CoxeterMatrix.H₃.graph = pathGraph 3 := by
  ext i j
  rw [graph_adj, pathGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- The two edges of H₃ have labels three and five, in that order. -/
theorem H₃_apply_of_adj {i j : Fin 3} (h : (pathGraph 3).Adj i j) :
    CoxeterMatrix.H₃ i j = if i = 2 ∨ j = 2 then 5 else 3 := by
  rw [pathGraph_adj] at h
  revert h
  fin_cases i <;> fin_cases j <;> decide

/-- The graph of H₄ is the path in index order. -/
@[simp] theorem graph_H₄ : CoxeterMatrix.H₄.graph = pathGraph 4 := by
  ext i j
  rw [graph_adj, pathGraph_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- In H₄ only the last edge is labelled five. -/
theorem H₄_apply_of_adj {i j : Fin 4} (h : (pathGraph 4).Adj i j) :
    CoxeterMatrix.H₄ i j = if i = 3 ∨ j = 3 then 5 else 3 := by
  rw [pathGraph_adj] at h
  revert h
  fin_cases i <;> fin_cases j <;> decide

/-- At Mathlib parameter zero the two dihedral generators commute. -/
@[simp] theorem graph_I_zero : (CoxeterMatrix.I 0).graph = ⊥ := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- A nonzero dihedral parameter gives a single edge. -/
@[simp] theorem graph_I {m : ℕ} (hm : m ≠ 0) : (CoxeterMatrix.I m).graph = pathGraph 2 := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · rw [graph_adj, I_apply_of_ne _ h, pathGraph_adj]
    omega

end CoxeterMatrix

/-- The Coxeter graph of the simply laced Coxeter matrix of a graph is the graph itself. -/
@[simp]
theorem SimpleGraph.graph_coxeterMatrix {V : Type*} (G : SimpleGraph V) :
    G.coxeterMatrix.graph = G := by
  ext i j
  rw [CoxeterMatrix.graph_adj]
  by_cases hij : i = j
  · simp [hij]
  · by_cases h : G.Adj i j <;> simp [hij, h]

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Two simple reflections commute when their indices are not adjacent in the Coxeter graph. -/
theorem commute_simple_of_not_adj {i i' : B} (h : ¬M.graph.Adj i i') :
    Commute (cs.simple i) (cs.simple i') := by
  rcases eq_or_ne i i' with rfl | hii'
  · exact Commute.refl _
  · exact cs.commute_simple_of_eq_two (not_not.mp fun h' ↦ h (M.graph_adj.mpr ⟨hii', h'⟩))

end CoxeterSystem
