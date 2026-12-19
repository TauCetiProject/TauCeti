/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.DynkinType.Multiset
import TauCeti.Algebra.Cluster.ExchangeMatrix.DynkinType.Realization
import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.FiniteType
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Examples of the Dynkin classification of mutation classes

Repeated components contribute with multiplicity. The connected examples include a matrix of
type G₂ and distinguish realizations of the same rank with different Dynkin types.
-/

public section

open scoped _root_.Matrix

namespace TauCeti.ExchangeMatrix

section Examples

private theorem diagramGraph_cartanCompanion_zero_fin_two :
    diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion = ⊥ := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem eq_of_reachable_zero_fin_two {u v : Fin 2}
    (hr : (diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion).Reachable u v) :
    u = v :=
  SimpleGraph.reachable_bot.mp (diagramGraph_cartanCompanion_zero_fin_two ▸ hr)

private theorem subsingleton_supp_zero_fin_two (a : Fin 2) :
    Subsingleton
      ((diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion).connectedComponentMk a).supp :=
  ⟨fun x y ↦ Subtype.ext
    ((eq_of_reachable_zero_fin_two (SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp x.property))).trans
      (eq_of_reachable_zero_fin_two (SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp y.property))).symm)⟩

private theorem exists_equiv_cartanCompanion_zero_fin_two (a : Fin 2) :
    ∃ e : ((diagramGraph (0 : Matrix (Fin 2) (Fin 2) ℤ).cartanCompanion).connectedComponentMk
        a).supp ≃ Fin (DynkinType.A 1).rank,
      ∀ i j, ((0 : Matrix (Fin 2) (Fin 2) ℤ).submatrix
          (fun x ↦ x.val) (fun x ↦ x.val)).cartanCompanion i j =
        (DynkinType.A 1).cartanMatrixᵀ (e i) (e j) := by
  have := subsingleton_supp_zero_fin_two a
  refine ⟨⟨fun _ ↦ ⟨0, by simp⟩,
    fun _ ↦ ⟨a, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,
    fun _ ↦ Subsingleton.elim _ _,
    fun x ↦ Fin.ext (by simp only [DynkinType.rank_A] at x ⊢; omega)⟩, fun i j ↦ ?_⟩
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp only [Matrix.cartanCompanion_apply_self, Matrix.transpose_apply]
  exact (DynkinType.cartanMatrix_apply_same (.A 1) _).symm

private theorem exists_isFiniteType_cartanCompanion_matrixMutationWord_zero_fin_two
    (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizer (fun _ ↦ 1)) :
    ∃ w : List (Fin 2), TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl (Fin 2)) (0 : Matrix (Fin 2) (Fin 2) ℤ)
        w).cartanCompanion := by
  refine ⟨[], ?_⟩
  rw [matrixMutationWord_nil]
  exact (h.isFiniteType_cartanCompanion_iff_of_card_le_two (by simp)).mpr fun _ _ _ ↦ by simp

/-- The `2 × 2` zero matrix has Dynkin-type multiset `{A₁, A₁}`. -/
example :
    ∃ (h : (0 : Matrix (Fin 2) (Fin 2) ℤ).IsSkewSymmetrizer (fun _ ↦ 1))
      (hft : ∃ w : List (Fin 2), TauCeti.IsFiniteType
        (matrixMutationWord (Function.Embedding.refl (Fin 2)) (0 : Matrix (Fin 2) (Fin 2) ℤ)
          w).cartanCompanion),
      h.isSkewSymmetrizable.dynkinTypeMultiset hft = {.A 1, .A 1} := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := 0
  have h : B.IsSkewSymmetrizer (fun _ ↦ 1) := ⟨fun _ ↦ one_pos, fun i j ↦ by simp [B]⟩
  have hft := exists_isFiniteType_cartanCompanion_matrixMutationWord_zero_fin_two h
  refine ⟨h, hft, ?_⟩
  classical
  let _ : Fintype (diagramGraph B.cartanCompanion).ConnectedComponent := Fintype.ofFinite _
  have hrep : ({.A 1, .A 1} : Multiset DynkinType) = Multiset.replicate 2 (.A 1) := rfl
  rw [h.isSkewSymmetrizable.dynkinTypeMultiset_eq_map_univ hft, hrep, Multiset.eq_replicate]
  have hcard : Fintype.card (diagramGraph B.cartanCompanion).ConnectedComponent = 2 := by
    rw [← Nat.card_eq_fintype_card, diagramGraph_cartanCompanion_zero_fin_two,
      SimpleGraph.natCard_connectedComponent_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨by simp [hcard], fun t ht ↦ ?_⟩
  rw [Multiset.mem_map] at ht
  obtain ⟨C, -, rfl⟩ := ht
  induction C using SimpleGraph.ConnectedComponent.ind with | h a =>
  obtain ⟨e, he⟩ := exists_equiv_cartanCompanion_zero_fin_two a
  exact (h.submatrix Subtype.val).isSkewSymmetrizable.dynkinTypeOfConnected_eq_of_valid _ _
    (by decide) [] e fun i j ↦ by
      rw [matrixMutationWord_nil]
      exact he i j

/-- The rank-2 exchange matrix `!![0, 1; -3, 0]` has Dynkin type `G₂`. -/
example :
    ∃ (h : (!![(0 : ℤ), 1; -3, 0]).IsSkewSymmetrizer ![3, 1])
      (hconn : (diagramGraph (!![(0 : ℤ), 1; -3, 0]).cartanCompanion).Connected)
      (hft : ∃ w : List (Fin 2), TauCeti.IsFiniteType
        (matrixMutationWord (Function.Embedding.refl (Fin 2)) !![(0 : ℤ), 1; -3, 0]
          w).cartanCompanion),
      h.isSkewSymmetrizable.dynkinTypeOfConnected hconn hft = .G2 := by
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -3, 0]
  have h : B.IsSkewSymmetrizer ![3, 1] :=
    ⟨fun i ↦ by fin_cases i <;> decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  have hcomp : B.cartanCompanion = DynkinType.G2.cartanMatrixᵀ.submatrix
      (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, DynkinType.cartanMatrix_G2, CartanMatrix.G₂]
  have hconn : (diagramGraph B.cartanCompanion).Connected := by
    refine ⟨fun i j ↦ ?_⟩
    have h01 : (diagramGraph B.cartanCompanion).Adj 0 1 :=
      h.diagramGraph_cartanCompanion_adj_iff.mpr (by simp [B])
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01.reachable
    · exact h01.symm.reachable
    · rfl
  have hft : ∃ w : List (Fin 2), TauCeti.IsFiniteType
      (matrixMutationWord (Function.Embedding.refl (Fin 2)) B w).cartanCompanion := by
    refine ⟨[], ?_⟩
    rw [matrixMutationWord_nil, hcomp]
    exact DynkinType.G2.isFiniteType_cartanMatrix.transpose.submatrix (Equiv.injective _)
  refine ⟨h, hconn, hft, h.isSkewSymmetrizable.dynkinTypeOfConnected_eq_of_valid hconn hft
    (by decide) [] (Equiv.swap (0 : Fin 2) 1) fun i j ↦ ?_⟩
  rw [matrixMutationWord_nil, hcomp]
  rfl

/-- Distinct valid Dynkin types have realizations in different mutation classes, even after
simultaneous relabelling of their indices. -/
theorem exists_inequivalent_realizations_of_dynkinType_ne {t₁ t₂ : DynkinType}
    (ht₁ : t₁.Valid) (ht₂ : t₂.Valid) (hne : t₁ ≠ t₂) :
    ∃ (B₁ : ExchangeMatrix (Function.Embedding.refl (Fin t₁.rank)))
      (B₂ : ExchangeMatrix (Function.Embedding.refl (Fin t₂.rank))),
      B₁.matrix.cartanCompanion = t₁.cartanMatrixᵀ ∧ B₂.matrix.cartanCompanion = t₂.cartanMatrixᵀ ∧
      TauCeti.IsFiniteType B₁.matrix.cartanCompanion ∧
      TauCeti.IsFiniteType B₂.matrix.cartanCompanion ∧
      ¬ ∃ (e : Fin t₁.rank ≃ Fin t₂.rank) (w : List (Fin t₂.rank)),
        B₁.matrix = (matrixMutationWord (Function.Embedding.refl (Fin t₂.rank))
          B₂.matrix w).submatrix e e := by
  obtain ⟨B₁, hB₁, -, hft₁, hc₁⟩ := DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose
    t₁ ht₁
  obtain ⟨B₂, hB₂, -, hft₂, hc₂⟩ := DynkinType.exists_exchangeMatrix_cartanCompanion_eq_transpose
    t₂ ht₂
  refine ⟨B₁, B₂, hB₁, hB₂, hft₁, hft₂, fun hmut ↦ hne ?_⟩
  have ht₁' := B₁.isSkewSymmetrizable_matrix.dynkinTypeOfConnected_eq_of_valid hc₁
    ⟨[], by simpa using hft₁⟩ ht₁ [] (Equiv.refl _) fun i j ↦ by
      simpa using congrArg (fun M ↦ M i j) hB₁
  have ht₂' := B₂.isSkewSymmetrizable_matrix.dynkinTypeOfConnected_eq_of_valid hc₂
    ⟨[], by simpa using hft₂⟩ ht₂ [] (Equiv.refl _) fun i j ↦ by
      simpa using congrArg (fun M ↦ M i j) hB₂
  rw [← ht₁', ← ht₂']
  exact (Matrix.IsSkewSymmetrizable.exists_equiv_matrixMutationWord_eq_iff_dynkinTypeOfConnected_eq
    B₁.isSkewSymmetrizable_matrix hc₁ ⟨[], by simpa using hft₁⟩
    B₂.isSkewSymmetrizable_matrix hc₂ ⟨[], by simpa using hft₂⟩).mp hmut

/-- Realizations of the distinct valid Dynkin types `B₃` and `C₃` of the same rank, that is,
exchange matrices whose Cartan companions are the transposed Cartan matrices of `B₃` and `C₃`,
have distinct mutation classes up to simultaneous relabelling. -/
example :
    ∃ (B₁ B₂ : ExchangeMatrix (Function.Embedding.refl (Fin 3))),
      B₁.matrix.cartanCompanion = (DynkinType.B 3).cartanMatrixᵀ ∧
      B₂.matrix.cartanCompanion = (DynkinType.C 3).cartanMatrixᵀ ∧
      TauCeti.IsFiniteType B₁.matrix.cartanCompanion ∧
      TauCeti.IsFiniteType B₂.matrix.cartanCompanion ∧
      ¬ ∃ (e : Fin 3 ≃ Fin 3) (w : List (Fin 3)),
        B₁.matrix = (matrixMutationWord (Function.Embedding.refl (Fin 3)) B₂.matrix w).submatrix
          e e :=
  exists_inequivalent_realizations_of_dynkinType_ne (t₁ := .B 3) (t₂ := .C 3)
    (by decide) (by decide) (fun h ↦ by cases h)

/-- Realizations of the distinct valid Dynkin types `A₆` and `E₆` of the same rank, that is,
exchange matrices whose Cartan companions are the transposed Cartan matrices of `A₆` and `E₆`,
have distinct mutation classes up to simultaneous relabelling. -/
example :
    ∃ (B₁ B₂ : ExchangeMatrix (Function.Embedding.refl (Fin 6))),
      B₁.matrix.cartanCompanion = (DynkinType.A 6).cartanMatrixᵀ ∧
      B₂.matrix.cartanCompanion = DynkinType.E6.cartanMatrixᵀ ∧
      TauCeti.IsFiniteType B₁.matrix.cartanCompanion ∧
      TauCeti.IsFiniteType B₂.matrix.cartanCompanion ∧
      ¬ ∃ (e : Fin 6 ≃ Fin 6) (w : List (Fin 6)),
        B₁.matrix = (matrixMutationWord (Function.Embedding.refl (Fin 6)) B₂.matrix w).submatrix
          e e :=
  exists_inequivalent_realizations_of_dynkinType_ne (t₁ := .A 6) (t₂ := .E6)
    (by decide) (by decide) (fun h ↦ by cases h)

end Examples

end TauCeti.ExchangeMatrix
