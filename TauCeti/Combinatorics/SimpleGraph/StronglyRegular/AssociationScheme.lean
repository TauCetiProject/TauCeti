/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Basic

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Strongly regular graphs are the association schemes with two classes

The diagonal, the edges and the nonedges of a finite simple graph `G` are recorded by the class
function `SimpleGraph.srgClass G : V → V → Fin (2 + 1)`: class `0` is the diagonal, class `1` the
adjacency relation and class `2` the nonadjacency of distinct vertices. Its adjacency matrices are
the identity `I`, the adjacency matrix `A` of `G` and the adjacency matrix `J - I - A` of the
complement, so its Bose–Mesner algebra is the real span of `I`, `A` and the all-ones matrix `J`.

This file proves that, for a graph that is neither complete nor edgeless, these classes form a
symmetric association scheme with two classes exactly when `G` is strongly regular, and that the
intersection numbers `p^c_11` of this scheme are the parameters `k`, `ℓ` and `μ`. It identifies
strongly regular graphs with the schemes of two classes, so that the theory of the Bose–Mesner
algebra of a scheme applies to them.

Mathlib's `SimpleGraph.IsSRGWith` admits the complete and the edgeless graph, whose classes miss
class `2`, respectively class `1`; the hypotheses `G ≠ ⊤` and `G ≠ ⊥` exclude them. Disconnected
strongly regular graphs, with `μ = 0`, are admitted.

## Main definitions

* `SimpleGraph.srgClass`: the class function of the diagonal, the edges and the nonedges.

## Main results

* `SimpleGraph.adjMat_srgClass_zero`, `SimpleGraph.adjMat_srgClass_one`,
  `SimpleGraph.adjMat_srgClass_two`: the adjacency matrices of the classes are `I`, `A` and the
  adjacency matrix of the complement.
* `SimpleGraph.IsRegularOfDegree.valency_srgClass`: for a `k`-regular graph the valencies of
  the classes are `1`, `k` and `|V| - k - 1`.
* `SimpleGraph.bmAlgebra_srgClass`: the Bose–Mesner algebra of the classes is the span of `I`,
  `A` and `J`.
* `SimpleGraph.IsSRGWith.mul_mem_bmAlgebra_srgClass`: for a strongly regular graph it is closed
  under multiplication.
* `SimpleGraph.IsSRGWith.adjMatrix_pow_mem_bmAlgebra_srgClass`: in particular it contains the
  powers of `A`.
* `SimpleGraph.IsSRGWith.isAssocScheme_srgClass`: the classes of a strongly regular graph that is
  neither complete nor edgeless form a scheme with two classes.
* `SimpleGraph.exists_isSRGWith_of_isAssocScheme_srgClass`: a graph whose classes form a scheme
  is strongly regular.
* `SimpleGraph.isAssocScheme_srgClass_iff`: for a graph that is neither complete nor edgeless,
  the classes form a scheme exactly when the graph is strongly regular.
* `SimpleGraph.IsSRGWith.intersectionNumber_srgClass_one_one`: the intersection numbers
  `p^c_11` are `k`, `ℓ` and `μ`.

## Implementation notes

For a strongly regular graph the span of `I`, `A` and `J` is closed under multiplication, by the
strongly regular equation `A² = (ℓ - μ) A + (k - μ) I + μ J` together with `A J = J A = k J` and
`J² = n J`. The entries of the products of the adjacency matrices of the classes are then
constant on the classes, which is the counting axiom of a scheme. Conversely, in a scheme `A²` is
a combination of the adjacency matrices of the classes, hence of `A`, `I` and `J`, which is the
strongly regular equation with real coefficients.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §9.1,
  p. 115, and §11.1, p. 166.
-/

public section

open Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

section Defs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The class function of a graph: class `0` is the diagonal, class `1` the adjacency relation and
class `2` the nonadjacency of distinct vertices. For a strongly regular graph that is neither
complete nor edgeless it is a symmetric association scheme with two classes
(`SimpleGraph.IsSRGWith.isAssocScheme_srgClass`). -/
def srgClass (x y : V) : Fin (2 + 1) :=
  if x = y then 0 else if G.Adj x y then 1 else 2

/-- Unfolds `SimpleGraph.srgClass`. -/
theorem srgClass_def (x y : V) :
    G.srgClass x y = if x = y then 0 else if G.Adj x y then 1 else 2 :=
  (rfl)

end Defs

variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}

/-! ### The three classes -/

/-- A pair is in class `0` exactly when it is on the diagonal. -/
@[simp]
theorem srgClass_eq_zero_iff : G.srgClass x y = 0 ↔ x = y := by
  rw [srgClass_def]
  split_ifs <;> simp_all

/-- A pair is in class `1` exactly when it is an edge. -/
@[simp]
theorem srgClass_eq_one_iff : G.srgClass x y = 1 ↔ G.Adj x y := by
  rw [srgClass_def]
  split_ifs with h h' <;> simp_all

/-- A pair is in class `2` exactly when it is a pair of distinct nonadjacent vertices. -/
@[simp]
theorem srgClass_eq_two_iff : G.srgClass x y = 2 ↔ x ≠ y ∧ ¬G.Adj x y := by
  rw [srgClass_def]
  split_ifs with h h' <;> simp_all

/-- Every vertex is in class `0` with itself. -/
@[simp]
theorem srgClass_self (x : V) : G.srgClass x x = 0 :=
  srgClass_eq_zero_iff.2 rfl

/-- An edge is in class `1`. -/
theorem srgClass_of_adj (h : G.Adj x y) : G.srgClass x y = 1 :=
  srgClass_eq_one_iff.2 h

/-- A pair of distinct nonadjacent vertices is in class `2`. -/
theorem srgClass_of_ne_of_not_adj (hne : x ≠ y) (h : ¬G.Adj x y) : G.srgClass x y = 2 :=
  srgClass_eq_two_iff.2 ⟨hne, h⟩

/-- The classes are symmetric. -/
theorem srgClass_comm (x y : V) : G.srgClass x y = G.srgClass y x := by
  simp only [srgClass_def, eq_comm (a := x), G.adj_comm x y]

/-- The adjacency matrix of class `0` is the identity. -/
@[simp]
theorem adjMat_srgClass_zero : adjMat G.srgClass 0 = 1 := by
  ext x y
  simp [Matrix.one_apply]

/-- The adjacency matrix of class `1` is the adjacency matrix of the graph. -/
@[simp]
theorem adjMat_srgClass_one : adjMat G.srgClass 1 = G.adjMatrix ℝ := by
  ext x y
  simp [adjMatrix_apply]

/-- The adjacency matrix of class `2` is the adjacency matrix of the complement. -/
@[simp]
theorem adjMat_srgClass_two : adjMat G.srgClass 2 = Gᶜ.adjMatrix ℝ := by
  ext x y
  simp [adjMatrix_apply]

/-! ### The Bose–Mesner algebra -/

/-- The identity lies in the Bose–Mesner algebra of the classes of a graph. -/
theorem one_mem_bmAlgebra_srgClass : (1 : Matrix V V ℝ) ∈ bmAlgebra G.srgClass := by
  simpa using adjMat_mem_bmAlgebra G.srgClass 0

/-- The adjacency matrix lies in the Bose–Mesner algebra of the classes of a graph. -/
theorem adjMatrix_mem_bmAlgebra_srgClass : G.adjMatrix ℝ ∈ bmAlgebra G.srgClass := by
  simpa using adjMat_mem_bmAlgebra G.srgClass 1

/-- The all-ones matrix lies in the Bose–Mesner algebra of the classes of a graph. -/
theorem of_one_mem_bmAlgebra_srgClass :
    (of fun _ _ ↦ (1 : ℝ) : Matrix V V ℝ) ∈ bmAlgebra G.srgClass :=
  matrixOf_mem_bmAlgebra G.srgClass fun _ ↦ 1

/-- The Bose–Mesner algebra of the classes of a graph is the real span of the identity, the
adjacency matrix and the all-ones matrix. -/
theorem bmAlgebra_srgClass :
    bmAlgebra G.srgClass =
      Submodule.span ℝ {1, G.adjMatrix ℝ, Matrix.of fun _ _ ↦ (1 : ℝ)} := by
  set S : Set (Matrix V V ℝ) := {1, G.adjMatrix ℝ, of fun _ _ ↦ 1}
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [bmAlgebra_eq_span, Submodule.span_le, Set.range_subset_iff]
    have h1 : (1 : Matrix V V ℝ) ∈ Submodule.span ℝ S := Submodule.subset_span (by simp [S])
    have hA : G.adjMatrix ℝ ∈ Submodule.span ℝ S := Submodule.subset_span (by simp [S])
    have hJ : (of fun _ _ ↦ 1 : Matrix V V ℝ) ∈ Submodule.span ℝ S :=
      Submodule.subset_span (by simp [S])
    -- The complement has adjacency matrix `J - I - A`.
    have h2 : adjMat G.srgClass 2 = (of fun _ _ ↦ 1) - 1 - G.adjMatrix ℝ := by
      rw [adjMat_srgClass_two, adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix, Pi.one_def,
        Pi.one_def]
    intro i
    fin_cases i
    · simpa using h1
    · simpa using hA
    · exact h2 ▸ sub_mem (sub_mem hJ h1) hA
  · simp only [S, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨one_mem_bmAlgebra_srgClass, adjMatrix_mem_bmAlgebra_srgClass,
      of_one_mem_bmAlgebra_srgClass⟩

variable [Fintype V] {n k ℓ μ : ℕ}

/-- The valencies of the classes of a `k`-regular graph with at least one vertex: `1` for the
diagonal, `k` for the edges and `|V| - k - 1` for the nonedges. -/
theorem IsRegularOfDegree.valency_srgClass [Nonempty V] (h : G.IsRegularOfDegree k) :
    valency G.srgClass = ![1, (k : ℝ), (Fintype.card V : ℝ) - k - 1] := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hk : k + 1 ≤ Fintype.card V := h v ▸ G.degree_lt_card_verts v
  -- Count the partners of a vertex in each class.
  have h0 := valency_eq_of_forall_card_filter_eq (rel := G.srgClass) (i := 0) (c := 1)
    fun x ↦ by simp [Finset.filter_eq]
  have h1 := valency_eq_of_forall_card_filter_eq (rel := G.srgClass) (i := 1) (c := k)
    fun x ↦ by rw [← h x, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; simp
  have h2 := valency_eq_of_forall_card_filter_eq (rel := G.srgClass) (i := 2)
    (c := Fintype.card V - 1 - k) fun x ↦ by
      rw [← h x, ← degree_compl, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      simp
  rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h2
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa [sub_sub, add_comm] using h2

/-- For a strongly regular graph, the Bose–Mesner algebra of its classes, the span of `I`, `A`
and `J` (`SimpleGraph.bmAlgebra_srgClass`), is closed under multiplication. -/
theorem IsSRGWith.mul_mem_bmAlgebra_srgClass (h : G.IsSRGWith n k ℓ μ) {M N : Matrix V V ℝ}
    (hM : M ∈ bmAlgebra G.srgClass) (hN : N ∈ bmAlgebra G.srgClass) :
    M * N ∈ bmAlgebra G.srgClass := by
  have h1 := one_mem_bmAlgebra_srgClass (G := G)
  have hA := adjMatrix_mem_bmAlgebra_srgClass (G := G)
  have hJ := of_one_mem_bmAlgebra_srgClass (G := G)
  -- It suffices to check the products of two of the generators `I`, `A`, `J`.
  rw [bmAlgebra_srgClass] at hM hN
  have hmul := Submodule.mul_mem_mul hM hN
  rw [Submodule.span_mul_span] at hmul
  refine Submodule.span_le.2 ?_ hmul
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  dsimp only
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP hQ
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
  · simpa using h1
  · simpa using hA
  · simpa using hJ
  · simpa using hA
  · rw [← sq, (isSRGWith_iff_adjMatrix_sq_eq.1 h).2]
    exact add_mem (add_mem (Submodule.smul_mem _ _ hA) (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ hJ)
  · rw [h.regular.adjMatrix_mul_of_one]
    exact Submodule.smul_mem _ _ hJ
  · simpa using hJ
  · rw [h.regular.of_one_mul_adjMatrix]
    exact Submodule.smul_mem _ _ hJ
  · rw [of_one_mul_of_one]
    exact Submodule.smul_mem _ _ hJ

/-- For a strongly regular graph, the Bose–Mesner algebra of its classes contains every power of
the adjacency matrix. -/
theorem IsSRGWith.adjMatrix_pow_mem_bmAlgebra_srgClass (h : G.IsSRGWith n k ℓ μ) (m : ℕ) :
    G.adjMatrix ℝ ^ m ∈ bmAlgebra G.srgClass := by
  induction m with
  | zero => simpa using one_mem_bmAlgebra_srgClass
  | succ m ih =>
    rw [pow_succ]
    exact h.mul_mem_bmAlgebra_srgClass ih adjMatrix_mem_bmAlgebra_srgClass

/-! ### Strongly regular graphs and schemes with two classes -/

/-- **The scheme of a strongly regular graph.** The diagonal, the edges and the nonedges of a
strongly regular graph that is neither complete nor edgeless form a symmetric association scheme
with two classes. -/
theorem IsSRGWith.isAssocScheme_srgClass (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) : IsAssocScheme G.srgClass where
  rel_eq_zero_iff _ _ := srgClass_eq_zero_iff
  rel_comm := srgClass_comm
  exists_rel_eq i := by
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hbot
    obtain ⟨c, d, hcd, hncd⟩ := ne_top_iff_exists_not_adj.1 htop
    fin_cases i
    · exact ⟨a, a, srgClass_self a⟩
    · exact ⟨a, b, srgClass_of_adj hab⟩
    · exact ⟨c, d, srgClass_of_ne_of_not_adj hcd hncd⟩
  card_eq i j x y x' y' hxy := by
    -- The entries of `A_i A_j` are constant on the classes, and they count the `z` in question.
    have hmem := h.mul_mem_bmAlgebra_srgClass (adjMat_mem_bmAlgebra G.srgClass i)
      (adjMat_mem_bmAlgebra G.srgClass j)
    have := (mem_bmAlgebra_iff G.srgClass).1 hmem x y x' y' hxy
    rw [adjMat_mul_adjMat_apply_eq_card, adjMat_mul_adjMat_apply_eq_card] at this
    exact_mod_cast this

/-- **A scheme with two classes gives a strongly regular graph.** A graph whose diagonal, edges and
nonedges form a symmetric association scheme is strongly regular. -/
theorem exists_isSRGWith_of_isAssocScheme_srgClass (h : IsAssocScheme G.srgClass) :
    ∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ := by
  refine (exists_isSRGWith_iff_exists_adjMatrix_sq_eq (R := ℝ)).2
    ⟨intersectionNumber G.srgClass 1 1 1 - intersectionNumber G.srgClass 1 1 2,
      intersectionNumber G.srgClass 1 1 0 - intersectionNumber G.srgClass 1 1 2,
      intersectionNumber G.srgClass 1 1 2, ?_⟩
  -- `A² = p⁰₁₁ I + p¹₁₁ A + p²₁₁ (J - I - A)`.
  rw [sq, ← adjMat_srgClass_one, h.adjMat_mul_adjMat, Fin.sum_univ_three]
  simp only [Fin.isValue, adjMat_srgClass_zero, adjMat_srgClass_one, adjMat_srgClass_two,
    adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix, Pi.one_def]
  module

/-- **Strongly regular graphs are the schemes with two classes.** For a graph that is neither
complete nor edgeless, the diagonal, the edges and the nonedges form a symmetric association scheme
with two classes exactly when the graph is strongly regular. -/
theorem isAssocScheme_srgClass_iff (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    IsAssocScheme G.srgClass ↔ ∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ :=
  ⟨exists_isSRGWith_of_isAssocScheme_srgClass,
    fun ⟨_, _, _, h⟩ ↦ h.isAssocScheme_srgClass htop hbot⟩

/-- The intersection numbers `p^c_11` of the scheme of a strongly regular graph that is neither
complete nor edgeless are `k` on the diagonal, `ℓ` on the edges and `μ` on the nonedges. -/
theorem IsSRGWith.intersectionNumber_srgClass_one_one (h : G.IsSRGWith n k ℓ μ) (htop : G ≠ ⊤)
    (hbot : G ≠ ⊥) : intersectionNumber G.srgClass 1 1 = ![(k : ℝ), ℓ, μ] := by
  have hS := h.isAssocScheme_srgClass htop hbot
  -- On a pair in class `c`, `p^c_11` is the entry of `A²`, a number of common neighbours.
  have key (x y : V) : intersectionNumber G.srgClass 1 1 (G.srgClass x y) =
      Fintype.card (G.commonNeighbors x y) := by
    rw [← hS.adjMat_mul_adjMat_apply, adjMat_srgClass_one, ← sq, adjMatrix_sq_apply]
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1 hbot
  obtain ⟨c, d, hcd, hncd⟩ := ne_top_iff_exists_not_adj.1 htop
  ext i
  fin_cases i
  · have := hS.adjMat_mul_adjMat_apply 1 1 a a
    rw [adjMat_srgClass_one, adjMatrix_mul_self_apply_self, srgClass_self, h.regular a] at this
    simpa using this.symm
  · simpa [srgClass_of_adj hab, h.of_adj a b hab] using key a b
  · simpa [srgClass_of_ne_of_not_adj hcd hncd, h.of_not_adj hcd hncd] using key c d

end SimpleGraph
