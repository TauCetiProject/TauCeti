/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.FiniteType.Graph
public import TauCeti.GroupTheory.Coxeter.Geometric.Comparison
import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy
import TauCeti.GroupTheory.Coxeter.Geometric.Finite
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Geometric
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

/-!
# Reduction of Coxeter diagrams to Dynkin diagrams

For the classification in Davis, *The Geometry and Topology of Coxeter Groups*,
Theorem C.1.2, lowering all edge labels to three on finite restrictions shows that
a positive definite Coxeter diagram is acyclic, even in infinite rank.
In finite rank, capping labels at four then retains the positions of all multiple edges.
In both steps an integral Cartan matrix with positive definite symmetrization realizes
the new labels. In the second step the signs of a vertex function tell which way to
orient each double edge. The vertex colours from
`SimpleGraph.IsAcyclic.exists_bool_eq_iff_of_adj` agree exactly on edges labelled three.
Positive definiteness transfers to the symmetrization by
`Matrix.IsGeneralizedCartan.posDef_symmetrization_iff_posDef_geometricGram`.
Thus `TauCeti.IsFiniteType.existsUnique_dynkinType` classifies the capped diagram.
-/

public section

open Matrix SimpleGraph TauCeti

namespace CoxeterMatrix

variable {ι : Type*} [Finite ι] (M : CoxeterMatrix ι)

private theorem exists_isFiniteType_of_le_four
    (hp : M.geometricForm.toQuadraticMap.PosDef) (hb : ∀ i j, M i j ≤ 4)
    (s : ι → Bool) (hs : ∀ i j, M.graph.Adj i j → (s i = s j ↔ M i j = 3)) :
    ∃ A : Matrix ι ι ℤ, IsFiniteType A ∧ diagramGraph A = M.graph ∧
      ∀ i j, coxeterOrder (A i j * A j i) = M i j := by
  let A : Matrix ι ι ℤ := .of fun i j ↦
    if M i j = 1 then 2 else if M i j = 2 then 0 else if M i j = 4 ∧ s i then -2 else -1
  let d (i : ι) : ℚ := if s i then 1 else 2
  have hd (i) : 0 < d i := by simp only [d]; split <;> norm_num
  have hA : A.IsGeneralizedCartan := by
    refine ⟨fun i ↦ by simp [A], fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · simp only [A, Matrix.of_apply, M.off_diagonal i j hij, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [A, Matrix.of_apply, M.symmetric j i]
      split_ifs <;> norm_num
  have hentry (i j) :
      coxeterOrder (A i j * A j i) = M i j ∧ (i ≠ j → A i j * A j i < 4) ∧
      d j * (A j i : ℚ) = d i * (A i j : ℚ) := by
    obtain rfl | hij := eq_or_ne i j
    · simp [hA.diag]
    have h (hne : M i j ≠ 2) := hs i j (M.graph_adj.mpr ⟨hij, hne⟩)
    have hz := M.ne_zero_of_geometricForm_posDef hp i j
    have hne := M.off_diagonal i j hij
    have hle := hb i j
    have hlow : 2 ≤ M i j := by omega
    simp only [A, Matrix.of_apply, M.symmetric j i, d]
    cases hi : s i <;> cases hj : s j <;> interval_cases M i j <;>
      norm_num only [coxeterOrder_zero, coxeterOrder_one, coxeterOrder_two, Bool.false_eq_true,
        false_and, true_and, ↓reduceIte] <;> grind
  classical
  have hM : coxeterMatrixOfGeneralizedCartanMatrix A = M := by
    ext i j
    rw [coxeterMatrixOfGeneralizedCartanMatrix_apply_eq_coxeterOrder A i j
      (hA.diag i) (hentry i j).2.1, (hentry i j).1]
  refine ⟨A, isFiniteType_of hA.diag hA.offDiag_nonpos hd ?_, ?_, fun i j ↦ (hentry i j).1⟩
  · rw [hA.posDef_symmetrization_iff_posDef_geometricGram hd
      (fun i j ↦ (hentry i j).2.2) (fun i j ↦ (hentry i j).2.1), hM]
    exact M.geometricForm_posDef_iff_posDef_geometricGram.mp hp
  · rw [← Matrix.graph_coxeterMatrixOfGeneralizedCartanMatrix, hM]

private theorem exists_isFiniteType_min (hp : M.geometricForm.toQuadraticMap.PosDef)
    (k : ℕ) (hk : k = 3 ∨ k = 4) (s : ι → Bool)
    (hs : ∀ i j, M.graph.Adj i j → (s i = s j ↔ min (M i j) k = 3)) :
    ∃ A : Matrix ι ι ℤ, IsFiniteType A ∧ diagramGraph A = M.graph ∧
      ∀ i j, coxeterOrder (A i j * A j i) = min (M i j) k := by
  let N : CoxeterMatrix ι := {
    M := .of fun i j ↦ min (M i j) k
    isSymm := by ext i j; simp [M.symmetric i j]
    diagonal := by intro i; rw [Matrix.of_apply, M.diagonal]; omega
    off_diagonal := by
      intro i j hij
      rw [Matrix.of_apply]
      have := M.off_diagonal i j hij
      omega }
  have he (i j) : N i j = min (M i j) k := Matrix.of_apply ..
  have hg : N.graph = M.graph := by
    ext i j
    rw [graph_adj, graph_adj, he]
    grind
  have hn := N.geometricForm_posDef_of_le (N := M) (f := id)
    (fun i j h ↦ by rw [he]; simp only [id_eq] at h ⊢; omega) hp
  rw [← hg]
  simp only [← he]
  exact N.exists_isFiniteType_of_le_four hn (fun i j ↦ by rw [he]; omega) s
    (fun i j h ↦ by rw [he]; exact hs i j (by rwa [hg] at h))

omit [Finite ι] in
/-- A positive definite Coxeter diagram is acyclic, even in infinite rank. -/
theorem isAcyclic_graph_of_geometricForm_posDef (hp : M.geometricForm.toQuadraticMap.PosDef) :
    M.graph.IsAcyclic := by
  intro v c hc
  let S := {i | i ∈ c.support}
  have : Finite S := c.support.finite_toSet.to_subtype
  have hp' := (M.restrict S).geometricForm_posDef_of_eq
    (M.restrict_apply S) hp
  obtain ⟨A, ha, hg, -⟩ := (M.restrict S).exists_isFiniteType_min hp' 3 (.inl rfl)
    (fun _ ↦ true) fun i j h ↦ by
      have := (M.restrict S).ne_zero_of_geometricForm_posDef hp' i j
      have := (M.restrict S).off_diagonal i j h.ne
      rw [graph_adj] at h
      simp only [true_iff]
      omega
  have hS := ha.isAcyclic_diagramGraph
  rw [hg, graph_restrict] at hS
  exact hS (c.induce S (fun _ ↦ id)) (Walk.isCycle_induce.mpr hc)

/-- For a connected positive definite diagram of finite rank, capping every label
at four gives the Coxeter matrix of a valid Dynkin type,
up to simultaneous permutation of rows and columns. -/
theorem exists_dynkinType_min_four (hc : M.graph.Connected)
    (hp : M.geometricForm.toQuadraticMap.PosDef) :
    ∃ t : DynkinType, t.Valid ∧ ∃ e : ι ≃ Fin t.rank,
      ∀ i j, min (M i j) 4 = t.coxeterMatrix (e i) (e j) := by
  obtain ⟨s, hs⟩ := (M.isAcyclic_graph_of_geometricForm_posDef hp).exists_bool_eq_iff_of_adj
    (fun i j ↦ M i j = 3) fun i j _ ↦ by rw [M.symmetric i j]
  obtain ⟨A, ha, hg, hm⟩ := M.exists_isFiniteType_min hp 4 (.inr rfl) s fun i j h ↦ by
    rw [hs i j h]
    omega
  rw [← hg] at hc
  obtain ⟨t, ⟨ht, e, he⟩, -⟩ := ha.existsUnique_dynkinType hc
  refine ⟨t, ht, e, fun i j ↦ ?_⟩
  rw [← hm, DynkinType.coxeterMatrix_apply, he, he]

end CoxeterMatrix
