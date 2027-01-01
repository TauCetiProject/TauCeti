/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Geometric
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import Mathlib.Algebra.Order.Positive.Field
import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy
import TauCeti.GroupTheory.Coxeter.FiniteType.Cartan
import TauCeti.GroupTheory.Coxeter.Geometric.Finite
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Graph

/-!
# Finite-type Cartan matrices and finite Coxeter groups

A generalized Cartan matrix is of finite type exactly when the Coxeter group of its Coxeter matrix
is finite. The matrix is not assumed symmetrizable: a finite Coxeter group has a forest as its
diagram, and on a forest a symmetrizer exists for every generalized Cartan matrix.

## Main results

* `Matrix.IsGeneralizedCartan.exists_symmetrizer_of_isAcyclic`: a generalized Cartan matrix whose
  diagram is a forest has a positive rational symmetrizer.
* `Matrix.IsGeneralizedCartan.isFiniteType_iff_posDef_geometricGram`: in finite rank, finite type
  means that the geometric Gram matrix is positive definite.
* `Matrix.IsGeneralizedCartan.isFiniteType_iff_finite`: finite type means that the Coxeter group is
  finite.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Proposition 4.9.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  § 6.4.
-/

public section

open TauCeti

namespace Matrix.IsGeneralizedCartan

variable {B : Type*} {A : Matrix B B ℤ}

/-- **A generalized Cartan matrix whose diagram is a forest is symmetrizable**, with positive
rational weights. -/
theorem exists_symmetrizer_of_isAcyclic (hA : A.IsGeneralizedCartan)
    (hG : (diagramGraph A).IsAcyclic) :
    ∃ d : B → ℚ, (∀ i, 0 < d i) ∧ ∀ i j, d j * (A j i : ℚ) = d i * (A i j : ℚ) := by
  have hneg (i j : B) (hij : (diagramGraph A).Adj i j) : (0 : ℚ) < -A i j := by
    obtain ⟨hne, h₀, -⟩ := diagramGraph_adj.mp hij
    have : A i j < 0 := lt_of_le_of_ne (hA.offDiag_nonpos i j hne) h₀
    exact_mod_cast neg_pos.mpr this
  -- Along an edge from `i` to `j` the weight is multiplied by `A i j / A j i`.
  let c (i j : B) (hij : (diagramGraph A).Adj i j) : {q : ℚ // 0 < q} := ⟨-A i j, hneg i j hij⟩
  let σ : (diagramGraph A).Dart → {q : ℚ // 0 < q} := fun a ↦
    c a.fst a.snd a.adj / c a.snd a.fst a.adj.symm
  have hσ : σ ∈ (diagramGraph A).oneCochains _ :=
    SimpleGraph.mem_oneCochains_iff.mpr fun a ↦ (inv_div _ _).symm
  obtain ⟨d, hd⟩ := SimpleGraph.FirstCohomology.mk_eq_one_iff.mp
    (hG.firstCohomology_mk_eq_one ⟨σ, hσ⟩)
  refine ⟨fun i ↦ d i, fun i ↦ (d i).property, fun i j ↦ ?_⟩
  by_cases hij : (diagramGraph A).Adj i j
  · have hval : d j / d i = σ ⟨(i, j), hij⟩ := by
      simpa only [SimpleGraph.coboundary_apply] using
        congrArg (fun c : (diagramGraph A).oneCochains _ ↦
          (c : (diagramGraph A).Dart → {q : ℚ // 0 < q}) ⟨(i, j), hij⟩) hd
    have h := congrArg Subtype.val (div_eq_div_iff_mul_eq_mul.mp hval)
    simp only [Positive.val_mul] at h
    linear_combination -h
  · rcases eq_or_ne i j with rfl | hne
    · rfl
    have h₀ : A i j = 0 := by
      by_contra h
      exact hij (diagramGraph_adj.mpr ⟨hne, h, fun h' ↦ h ((hA.zero_comm i j).mpr h')⟩)
    simp [h₀, (hA.zero_comm i j).mp h₀]

variable [DecidableEq B]

/-- In finite rank, a generalized Cartan matrix is of finite type exactly when the geometric Gram
matrix of its Coxeter matrix is positive definite. -/
theorem isFiniteType_iff_posDef_geometricGram [Finite B] (hA : A.IsGeneralizedCartan) :
    IsFiniteType A ↔ (coxeterMatrixOfGeneralizedCartanMatrix A).geometricGram.PosDef := by
  refine ⟨IsFiniteType.posDef_geometricGram, fun h ↦ ?_⟩
  have hp := (CoxeterMatrix.geometricForm_posDef_iff_posDef_geometricGram _).mpr h
  have hlt (i j : B) (hij : i ≠ j) : A i j * A j i < 4 := by
    by_contra! h₄
    exact CoxeterMatrix.ne_zero_of_geometricForm_posDef _ hp i j
      (coxeterMatrixOfGeneralizedCartanMatrix_apply_of_four_le A hij h₄)
  have hac := CoxeterMatrix.isAcyclic_graph_of_geometricForm_posDef _ hp
  rw [graph_coxeterMatrixOfGeneralizedCartanMatrix] at hac
  obtain ⟨d, hd, hs⟩ := hA.exists_symmetrizer_of_isAcyclic hac
  exact isFiniteType_of hA.diag hA.offDiag_nonpos hd
    ((hA.posDef_symmetrization_iff_posDef_geometricGram hd hs hlt).mpr h)

/-- **A generalized Cartan matrix is of finite type exactly when its Coxeter group is finite.** -/
theorem isFiniteType_iff_finite (hA : A.IsGeneralizedCartan) {W : Type*} [Group W]
    (cs : CoxeterSystem (coxeterMatrixOfGeneralizedCartanMatrix A) W) :
    IsFiniteType A ↔ Finite W := by
  rw [cs.finite_iff_geometricForm_posDef,
    CoxeterMatrix.geometricForm_posDef_iff_posDef_geometricGram]
  refine ⟨fun h ↦ ⟨h.finite, h.posDef_geometricGram⟩, fun ⟨_, h⟩ ↦ ?_⟩
  exact hA.isFiniteType_iff_posDef_geometricGram.mpr h

end Matrix.IsGeneralizedCartan
