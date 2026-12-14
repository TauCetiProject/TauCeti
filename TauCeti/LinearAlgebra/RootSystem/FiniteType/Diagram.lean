/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The diagram of a finite-type Cartan matrix is a forest

The elimination tools of `TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic` are stated entrywise:
they say that certain patterns of nonzero entries cannot occur together. The classification of
finite-type Cartan matrices reads them as statements about a graph, the *diagram* of the matrix,
whose vertices are the indices and whose edges are the nonzero off-diagonal pairs. This file
introduces that graph and records the two global shape theorems the classification runs on: the
diagram of a finite-type matrix is **acyclic**, and every vertex of it has degree at most `3`. A
connected finite-type diagram is therefore a **tree**, with exactly one fewer edge than it has
vertices, and the Dynkin diagram of an irreducible root system is one such tree.

Acyclicity is the graph form of `TauCeti.IsFiniteType.exists_apply_succ_eq_zero`, whose statement is
about a cyclic list of indices; the list is supplied by Mathlib's characterization of acyclicity as
containing no copy of a cycle graph, `SimpleGraph.isAcyclic_iff_free_cycleGraph`. Connectedness in
the root-system case is irreducibility, which Mathlib packages as
`RootPairing.Base.induction_on_cartanMatrix`.

## Main definitions

* `TauCeti.diagramGraph`: the diagram of an integer matrix, a `SimpleGraph` on its index type,
  joining two distinct indices when the entries of the transposed pair are both nonzero.
* `TauCeti.diagramGraphIsoOfEqSubmatrix`: the isomorphism of diagrams induced by a simultaneous
  relabelling along an equivalence.

## Main results

* `TauCeti.diagramGraph_submatrix`: the diagram of a principal submatrix is the pullback of the
  diagram along the reindexing.
* `TauCeti.DynkinType.diagramGraph_cartanMatrix_A` and
  `TauCeti.DynkinType.diagramGraph_cartanMatrix_of_not_isSimplyLaced`: the type `Aₙ` diagram and
  the unweighted diagram of every multiply-laced `DynkinType` (`Bₙ`, `Cₙ`, `F₄`, `G₂`) equal the
  path graph of their rank.
* `TauCeti.DynkinType.exists_isSimplyLaced_diagramGraph_iso`: every standard Dynkin diagram is
  isomorphic as a simple graph to the diagram of a simply-laced type, preserving validity.
* `TauCeti.IsFiniteType.isAcyclic_diagramGraph`: **the diagram of a finite-type matrix is a
  forest**. The affine diagrams `Ãₙ` for `n ≥ 2`, the ones whose diagrams are cycles, are excluded
  here in one theorem.
* `TauCeti.IsFiniteType.exists_chain_of_reachable`: two vertices in the same component are joined
  by a chain of distinct indices whose consecutive matrix entries are nonzero and whose
  nonconsecutive entries vanish. This is the bridge from graph paths to the principal-submatrix
  arguments used in the classification.
* `TauCeti.IsFiniteType.degree_le_three`: **the degree bound**, in graph form.
* `TauCeti.IsFiniteType.apply_mul_apply_eq_one_iff_of_symmetrizer`: an edge of a finite-type
  diagram is single exactly when a symmetrizer takes the same value at its two ends.
* `TauCeti.IsFiniteType.isTree_diagramGraph` and
  `TauCeti.IsFiniteType.card_edgeFinset_add_one_eq_card`: a connected finite-type diagram is a tree,
  and so has one fewer edge than it has vertices.
* `TauCeti.isTree_diagramGraph_cartanMatrix` and
  `TauCeti.card_edgeFinset_add_one_eq_card_support`: **the Dynkin diagram of an irreducible reduced
  crystallographic finite root system is a tree**, whose edges number one fewer than its simple
  roots. Connectedness is `TauCeti.preconnected_diagramGraph_cartanMatrix`.

## References

This file supplies the "no cycles" and "`n - 1` edges" steps of the classification of finite-type
Cartan matrices. See J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
§11.4, where the shape of an admissible diagram is deduced from exactly these two facts, and
Bourbaki, *Lie Groups and Lie Algebras, Chapters 4-6*, Ch. VI §4.
-/

public section

namespace TauCeti

variable {B : Type*} {A : Matrix B B ℤ}

/-- The **diagram** of an integer matrix: the graph on the index type joining two distinct indices
when both entries of the transposed pair are nonzero.

For a generalized Cartan matrix, and so for a matrix of finite type, one of the two entries is
nonzero exactly when the other is (`TauCeti.IsFiniteType.diagramGraph_adj_iff`), and the definition
is the expected one. Asking for both is what makes the relation symmetric for an arbitrary matrix,
where it is the diagram of the symmetrized vanishing pattern; the symmetrization that
`SimpleGraph.fromRel` performs is then a duplication, and `TauCeti.diagramGraph_adj` reads the
adjacency back off. -/
def diagramGraph (A : Matrix B B ℤ) : SimpleGraph B :=
  SimpleGraph.fromRel fun i j ↦ A i j ≠ 0 ∧ A j i ≠ 0

@[simp]
theorem diagramGraph_adj {i j : B} :
    (diagramGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 ∧ A j i ≠ 0 := by
  rw [diagramGraph, SimpleGraph.fromRel_adj]
  tauto

/-- Transposing a matrix does not change its diagram. -/
@[simp]
theorem diagramGraph_transpose (A : Matrix B B ℤ) :
    diagramGraph A.transpose = diagramGraph A := by
  ext i j
  simp only [diagramGraph_adj, Matrix.transpose_apply]
  exact and_congr Iff.rfl and_comm

namespace SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I) {α : Type*}
    (c : (diagramGraph A.cartan).Coloring α)

/-- Two distinct vertices of the same colour have zero Cartan entry. -/
theorem cartan_apply_eq_zero_of_color_eq {i j : I} (hij : i ≠ j) (hc : c i = c j) :
    A.cartan i j = 0 := by
  by_contra h
  have hji : A.cartan j i ≠ 0 := fun hji ↦ h ((A.isGeneralizedCartan.zero_comm i j).mpr hji)
  exact c.valid (diagramGraph_adj.mpr ⟨hij, h, hji⟩) hc

end SymmetrizableDatum

instance [DecidableEq B] (A : Matrix B B ℤ) : DecidableRel (diagramGraph A).Adj :=
  fun _ _ ↦ decidable_of_iff _ diagramGraph_adj.symm

/-- **The diagram of a principal submatrix is the pullback of the diagram.** Restricting a matrix
to an injectively indexed family of indices deletes from its diagram exactly the vertices outside
that family, keeping every edge between two of the remaining ones. -/
theorem diagramGraph_submatrix {C : Type*} {f : C → B} (hf : Function.Injective f)
    (A : Matrix B B ℤ) : diagramGraph (A.submatrix f f) = (diagramGraph A).comap f := by
  ext i j
  rw [diagramGraph_adj, SimpleGraph.comap_adj, diagramGraph_adj, Matrix.submatrix_apply,
    Matrix.submatrix_apply, hf.ne_iff]

/-- A simultaneous relabelling `A' = A.submatrix e e` along an equivalence `e` induces an
isomorphism of diagrams, acting on vertices by `e`. -/
def diagramGraphIsoOfEqSubmatrix {C : Type*} (e : C ≃ B) {A : Matrix B B ℤ} {A' : Matrix C C ℤ}
    (h : A' = A.submatrix e e) : diagramGraph A' ≃g diagramGraph A where
  toEquiv := e
  map_rel_iff' {a b} := by
    rw [h, diagramGraph_submatrix e.injective, SimpleGraph.comap_adj]

@[simp]
theorem diagramGraphIsoOfEqSubmatrix_apply {C : Type*} (e : C ≃ B) {A : Matrix B B ℤ}
    {A' : Matrix C C ℤ} (h : A' = A.submatrix e e) (x : C) :
    diagramGraphIsoOfEqSubmatrix e h x = e x :=
  (rfl)

namespace DynkinType

/-- **The diagram of type `Aₙ` is the path graph**: in Bourbaki's numbering, the nodes `i` and `j`
are joined exactly when they are consecutive. -/
@[simp]
theorem diagramGraph_cartanMatrix_A (n : ℕ) :
    (diagramGraph (CartanMatrix.A n) : _root_.SimpleGraph (Fin n)) =
      _root_.SimpleGraph.pathGraph n := by
  ext i j
  rw [diagramGraph_adj, _root_.SimpleGraph.pathGraph_adj]
  simp [CartanMatrix.A, Fin.ext_iff]
  omega

/-- **The diagram of type `Bₙ` is the path graph**: forgetting bond multiplicities joins
consecutive nodes. -/
@[simp]
theorem diagramGraph_cartanMatrix_B (n : ℕ) :
    (diagramGraph (CartanMatrix.B n) : _root_.SimpleGraph (Fin n)) =
      _root_.SimpleGraph.pathGraph n := by
  ext i j
  rw [diagramGraph_adj, _root_.SimpleGraph.pathGraph_adj]
  simp [CartanMatrix.B, Fin.ext_iff]
  omega

/-- **The diagram of type `Cₙ` is the path graph**: forgetting bond multiplicities joins
consecutive nodes. -/
@[simp]
theorem diagramGraph_cartanMatrix_C (n : ℕ) :
    (diagramGraph (CartanMatrix.C n) : _root_.SimpleGraph (Fin n)) =
      _root_.SimpleGraph.pathGraph n := by
  ext i j
  rw [diagramGraph_adj, _root_.SimpleGraph.pathGraph_adj]
  simp [CartanMatrix.C, Fin.ext_iff]
  omega

/-- **The diagram of type `F₄` is the path graph on `4` nodes.** -/
@[simp]
theorem diagramGraph_cartanMatrix_F4 :
    (diagramGraph CartanMatrix.F₄ : _root_.SimpleGraph (Fin 4)) =
      _root_.SimpleGraph.pathGraph 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **The diagram of `G₂` is the path graph on `2` nodes.** -/
@[simp]
theorem diagramGraph_cartanMatrix_G2 :
    (diagramGraph CartanMatrix.G₂ : _root_.SimpleGraph (Fin 2)) =
      _root_.SimpleGraph.pathGraph 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The unweighted diagram of every multiply-laced `DynkinType` is the path graph of its rank. -/
theorem diagramGraph_cartanMatrix_of_not_isSimplyLaced {t : DynkinType} (ht : ¬ t.IsSimplyLaced) :
    (diagramGraph t.cartanMatrix : _root_.SimpleGraph (Fin t.rank)) =
      _root_.SimpleGraph.pathGraph t.rank := by
  cases t with
  | A _ | D _ | E6 | E7 | E8 => simp at ht
  | B n => rw [cartanMatrix_B]; exact diagramGraph_cartanMatrix_B n
  | C n => rw [cartanMatrix_C]; exact diagramGraph_cartanMatrix_C n
  | F4 => rw [cartanMatrix_F4]; exact diagramGraph_cartanMatrix_F4
  | G2 => rw [cartanMatrix_G2]; exact (diagramGraph_transpose _).trans diagramGraph_cartanMatrix_G2

/-- Every standard Dynkin diagram is isomorphic to the diagram of a simply-laced Dynkin type of the
same rank (preserving validity), since the underlying simple graphs of `Bₙ`, `Cₙ`, `F₄`, and `G₂`
are path graphs. -/
theorem exists_isSimplyLaced_diagramGraph_iso (t : DynkinType) :
    ∃ s : DynkinType, s.IsSimplyLaced ∧ (t.Valid → s.Valid) ∧
      Nonempty (diagramGraph t.cartanMatrix ≃g diagramGraph s.cartanMatrix) := by
  by_cases ht : t.IsSimplyLaced
  · exact ⟨t, ht, id, ⟨SimpleGraph.Iso.refl⟩⟩
  · refine ⟨.A t.rank, by simp, fun hv => ?_, ⟨?_⟩⟩
    · cases t <;> simp_all <;> omega
    · simp only [t.diagramGraph_cartanMatrix_of_not_isSimplyLaced ht,
        DynkinType.rank_A, DynkinType.cartanMatrix_A, DynkinType.diagramGraph_cartanMatrix_A]
      exact SimpleGraph.Iso.refl

end DynkinType

/-- Two nodes of the `Aₙ` diagram are joined exactly when they are consecutive. -/
theorem diagramGraph_A_adj (n : ℕ) (i j : Fin n) :
    (diagramGraph (DynkinType.A n).cartanMatrix : SimpleGraph (Fin n)).Adj i j ↔
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
  rw [DynkinType.cartanMatrix_A, DynkinType.diagramGraph_cartanMatrix_A,
    SimpleGraph.pathGraph_adj]

/-- From rank three on, two nodes of the `Dₙ` diagram, numbered as in `CartanMatrix.D`, are joined
exactly when they are consecutive on the long arm `2, …, n - 1`, or one is the branch node `2` and
the other a leaf `0` or `1`. -/
theorem diagramGraph_D_adj {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (diagramGraph (DynkinType.D n).cartanMatrix : SimpleGraph (Fin n)).Adj i j ↔
      (i : ℕ) + 1 = j ∧ 2 ≤ (i : ℕ) ∨ (j : ℕ) + 1 = i ∧ 2 ≤ (j : ℕ) ∨
        (i : ℕ) = 2 ∧ (j : ℕ) < 2 ∨ (j : ℕ) = 2 ∧ (i : ℕ) < 2 := by
  rw [DynkinType.cartanMatrix_D, diagramGraph_adj]
  simp only [CartanMatrix.D, Matrix.of_apply, ne_eq, Fin.ext_iff]
  have := i.isLt
  have := j.isLt
  split_ifs <;> simp <;> omega

/-- Below rank three the `Dₙ` diagram has no edges. -/
theorem not_diagramGraph_D_adj {n : ℕ} (hn : n < 3) (i j : Fin n) :
    ¬(diagramGraph (DynkinType.D n).cartanMatrix : SimpleGraph (Fin n)).Adj i j := by
  rw [DynkinType.cartanMatrix_D, diagramGraph_adj]
  rintro ⟨hij, h, -⟩
  have hn' : n ≤ 2 := by omega
  simp [CartanMatrix.D, hn', hij] at h

namespace IsFiniteType


/-- **Adjacency in the diagram of a finite-type matrix is a single nonvanishing condition**, the
vanishing pattern of such a matrix being symmetric. -/
theorem diagramGraph_adj_iff (h : IsFiniteType A) {i j : B} :
    (diagramGraph A).Adj i j ↔ i ≠ j ∧ A i j ≠ 0 := by
  rw [diagramGraph_adj]
  exact ⟨fun hadj ↦ ⟨hadj.1, hadj.2.1⟩,
    fun hadj ↦ ⟨hadj.1, hadj.2, fun hc ↦ hadj.2 ((h.isGeneralizedCartan.zero_comm _ _).mp hc)⟩⟩

/-- **The diagram of a finite-type matrix is a forest.** No walk of the diagram that returns to its
start is a cycle.

A cycle in a graph is a copy of a cycle graph of length at least three
(`SimpleGraph.isAcyclic_iff_free_cycleGraph`), so its vertices are a list of at least three distinct
indices each joined to its cyclic successor, which is what
`TauCeti.IsFiniteType.exists_apply_succ_eq_zero` forbids. -/
theorem isAcyclic_diagramGraph (h : IsFiniteType A) : (diagramGraph A).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  rintro n hn ⟨f⟩
  have : NeZero n := ⟨by omega⟩
  -- The vertices of the copy are distinct, and each is joined to its cyclic successor.
  obtain ⟨k, hk⟩ := h.exists_apply_succ_eq_zero hn f.injective
  have hadj : (SimpleGraph.cycleGraph n).Adj k (k + 1) := by
    rw [SimpleGraph.cycleGraph_adj', add_sub_cancel_left, Fin.val_one',
      Nat.mod_eq_of_lt (by omega)]
    exact Or.inr rfl
  exact (diagramGraph_adj.mp (f.toHom.map_adj hadj)).2.1 hk

/-- **A reachable pair in a finite-type diagram is joined by an induced matrix chain.** More
precisely, there are vertices `w 0, ..., w n` with the prescribed endpoints, no repetitions,
nonzero entries between consecutive vertices, and zero entries between vertices separated by at
least one intermediate vertex.

The no-chord conclusion is the part not supplied merely by choosing a graph path. It follows from
the diagram being acyclic, and is what lets a classification argument identify the corresponding
principal submatrix with a chain-shaped model rather than only a matrix containing the chain's
edges. Nothing is asserted about vertices outside the chain. -/
theorem exists_chain_of_reachable (h : IsFiniteType A) {u v : B}
    (huv : (diagramGraph A).Reachable u v) :
    ∃ (n : ℕ) (w : ℕ → B), w 0 = u ∧ w n = v ∧
      Set.InjOn w {i | i ≤ n} ∧
      (∀ i, i < n → A (w i) (w (i + 1)) ≠ 0) ∧
      ∀ i j, i + 1 < j → j ≤ n → A (w i) (w j) = 0 := by
  classical
  let p : (diagramGraph A).Path u v := huv.some.toPath
  let q : (diagramGraph A).Walk u v := p
  have hq : q.IsPath := p.isPath
  refine ⟨q.length, q.getVert, ?_, ?_, ?_, ?_, ?_⟩
  · exact q.getVert_zero
  · exact q.getVert_length
  · exact hq.getVert_injOn
  · intro i hi
    exact (h.diagramGraph_adj_iff.mp (q.adj_getVert_succ hi)).2
  · intro i j hij hj
    by_contra hne
    have hne' : q.getVert i ≠ q.getVert j := fun heq ↦ by
      have := hq.getVert_injOn (by omega : i ≤ q.length) hj heq
      omega
    exact h.isAcyclic_diagramGraph.not_adj_getVert_of_add_one_lt hq hij hj
      (h.diagramGraph_adj_iff.mpr ⟨hne', hne⟩)

/-- **The degree bound in graph form**: no index of a finite-type matrix has four neighbours in the
diagram, so a finite-type diagram branches into at most three arms. -/
theorem degree_le_three [Fintype B] [DecidableEq B] (h : IsFiniteType A) (i : B) :
    (diagramGraph A).degree i ≤ 3 :=
  h.card_le_three_of_forall_apply_ne_zero (SimpleGraph.notMem_neighborFinset_self _ i)
    fun _ hj ↦ (diagramGraph_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)).2.1

/-- **An edge of a finite-type diagram is single exactly when the symmetrizer agrees at its two
ends.** A symmetrizer satisfies `d i * A i j = d j * A j i`; the entries of a single edge are both
`-1`, while those of a multiple edge differ, so the symmetrizer then differs at the two ends. -/
theorem apply_mul_apply_eq_one_iff_of_symmetrizer (h : IsFiniteType A) {d : B → ℚ}
    (hd : ∀ i, 0 < d i) (hsym : ∀ i j, d i * (A i j : ℚ) = d j * (A j i : ℚ)) {i j : B}
    (hadj : (diagramGraph A).Adj i j) : A i j * A j i = 1 ↔ d i = d j := by
  obtain ⟨hij, hi, hj⟩ := diagramGraph_adj.mp hadj
  have hmem := h.apply_mul_apply_mem_of_ne hij
  have hi' : A i j ≤ -1 := by have := h.isGeneralizedCartan.offDiag_nonpos _ _ hij; omega
  have hj' : A j i ≤ -1 := by have := h.isGeneralizedCartan.offDiag_nonpos _ _ hij.symm; omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hs := hsym i j
  constructor
  · intro h1
    have ha : A i j = -1 := by nlinarith [mul_le_mul_of_nonpos_left hj' (by omega : A i j ≤ 0)]
    have hb : A j i = -1 := by nlinarith [mul_le_mul_of_nonpos_left hi' (by omega : A j i ≤ 0)]
    rw [ha, hb] at hs
    push_cast at hs
    linarith
  · intro hdij
    rw [hdij] at hs
    have heq : A i j = A j i := by exact_mod_cast mul_left_cancel₀ (hd j).ne' hs
    rw [heq] at hmem ⊢
    have hle : A j i * A j i ≤ 3 := by rcases hmem with h' | h' | h' | h' <;> linarith
    rcases (by omega : A j i = -1 ∨ A j i ≤ -2) with h1 | h2
    · rw [h1]; norm_num
    · nlinarith

/-- **A connected finite-type diagram is a tree.** For the Cartan matrix of a base this is the
irreducible case, the one the classification enumerates. -/
theorem isTree_diagramGraph (h : IsFiniteType A) (hconn : (diagramGraph A).Connected) :
    (diagramGraph A).IsTree :=
  ⟨hconn, h.isAcyclic_diagramGraph⟩

/-- **A connected finite-type diagram has one edge fewer than it has vertices.** This is the
counting form of acyclicity, and the constraint that the enumeration of admissible diagrams is run
against. -/
theorem card_edgeFinset_add_one_eq_card [Fintype B] [DecidableEq B] (h : IsFiniteType A)
    (hconn : (diagramGraph A).Connected) :
    (diagramGraph A).edgeFinset.card + 1 = Fintype.card B :=
  (h.isTree_diagramGraph hconn).card_edgeFinset

end IsFiniteType

section RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]

/-- **The Dynkin diagram of an irreducible root system is connected.** Irreducibility of a root
pairing says that the roots do not split into two mutually orthogonal families, and Mathlib records
it as the induction principle `RootPairing.Base.induction_on_cartanMatrix`: a property of the simple
roots that propagates along nonzero Cartan entries holds everywhere once it holds somewhere. Being
reachable from a fixed simple root is such a property. -/
theorem preconnected_diagramGraph_cartanMatrix [P.IsReduced] [P.IsIrreducible] (b : P.Base) :
    (diagramGraph b.cartanMatrix).Preconnected := by
  intro i j
  refine b.induction_on_cartanMatrix (fun k ↦ (diagramGraph b.cartanMatrix).Reachable i k)
    (SimpleGraph.Reachable.refl i) fun p q hp hne ↦ ?_
  rcases eq_or_ne p q with rfl | hpq
  · exact hp
  · exact hp.trans (SimpleGraph.Adj.reachable (diagramGraph_adj.mpr
      ⟨hpq, fun hc ↦ hne (b.cartanMatrix_apply_eq_zero_iff_symm.mp hc), hne⟩))

variable [Nonempty ι] [P.IsRootSystem] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

omit [P.IsRootSystem] in
include b in
/-- **The Dynkin diagram of an irreducible root system is connected**, as a `Connected` graph: a
root system with at least one root has at least one simple root. -/
theorem connected_diagramGraph_cartanMatrix : (diagramGraph b.cartanMatrix).Connected := by
  have : Nonempty b.support := b.support_nonempty.to_subtype
  exact ⟨preconnected_diagramGraph_cartanMatrix b⟩

/-- **The Dynkin diagram of an irreducible root system is a tree.** Both halves are theorems about
the Cartan matrix: acyclicity because it is of finite type, connectedness because the root system is
irreducible. -/
theorem isTree_diagramGraph_cartanMatrix : (diagramGraph b.cartanMatrix).IsTree :=
  (isFiniteType_cartanMatrix b).isTree_diagramGraph (connected_diagramGraph_cartanMatrix b)

/-- **The Dynkin diagram of an irreducible root system has one edge fewer than it has simple
roots.** With the degree bound of `TauCeti.IsFiniteType.degree_le_three`, this is the shape
constraint that the enumeration of the admissible diagrams is run against. -/
theorem card_edgeFinset_add_one_eq_card_support [DecidableEq b.support] :
    (diagramGraph b.cartanMatrix).edgeFinset.card + 1 = b.support.card :=
  (Fintype.card_coe b.support) ▸ (isTree_diagramGraph_cartanMatrix b).card_edgeFinset

end RootPairing

end TauCeti
