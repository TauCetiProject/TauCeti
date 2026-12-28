/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.AssociationScheme.Johnson
public import TauCeti.Combinatorics.SimpleGraph.Kneser

/-!
# Transport from the Kneser graph to the Johnson scheme

For `k ≥ 1`, two distinct `k`-sets are adjacent in the Kneser graph precisely when
they are in the last class of the Johnson scheme. The vertex equivalence transports
the adjacency matrix and its eigenvectors between the two index types.

## Main definitions

* `TauCeti.kneserVertexEquiv`: the vertices of `KG(α, k)` as vertices of the Johnson scheme.

## Main results

* `TauCeti.adjMatrix_kneserGraph_eq_submatrix`: for `k ≥ 1`, the adjacency matrix of `KG(α, k)` is
  the matrix of class `k` of the Johnson scheme.
* `TauCeti.adjMat_johnsonRel_mulVec_eq_smul_of_kneserGraph`: eigenvectors of `KG(α, k)` are
  eigenvectors of that matrix.
-/

public section

open Finset Matrix SimpleGraph

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The identification of the vertices of the Kneser graph `KG(α, k)` with those of the Johnson
scheme; it does not change the underlying finset. Vectors and matrices are carried from one index
type to the other along this bijection. -/
def kneserVertexEquiv (α : Type*) (k : ℕ) :
    {s : Finset α | s.card = k} ≃ Set.powersetCard α k :=
  Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_iff.symm

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem coe_kneserVertexEquiv (A : {s : Finset α | s.card = k}) :
    (kneserVertexEquiv α k A : Finset α) = A := (rfl)

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem coe_kneserVertexEquiv_symm (A : Set.powersetCard α k) :
    ((kneserVertexEquiv α k).symm A : Finset α) = A := (rfl)

omit [Fintype α] in
/-- For `k ≥ 1` the adjacency matrix of the Kneser graph is the matrix of class `k` of the Johnson
scheme. -/
theorem adjMatrix_kneserGraph_eq_submatrix (hk : 0 < k) :
    (kneserGraph α k).adjMatrix ℝ = (adjMat (johnsonRel (α := α) (k := k)) (Fin.last k)).submatrix
      (kneserVertexEquiv α k) (kneserVertexEquiv α k) := by
  ext A B
  rw [adjMatrix_apply, submatrix_apply, adjMat_apply]
  refine if_congr ?_ rfl rfl
  rw [johnsonRel_eq_iff_card_inter, kneserGraph_adj_iff_disjoint hk, Fin.val_last, Nat.sub_self,
    card_eq_zero, disjoint_iff_inter_eq_empty]
  simp

/-- For `k ≥ 1`, an eigenvector of the Kneser graph, carried to the vertices of the Johnson scheme,
is an eigenvector of the matrix of class `k` for the same eigenvalue. -/
theorem adjMat_johnsonRel_mulVec_eq_smul_of_kneserGraph (hk : 0 < k) {μ : ℝ}
    {v : {s : Finset α | s.card = k} → ℝ}
    (hv : (kneserGraph α k).adjMatrix ℝ *ᵥ v = μ • v) :
    adjMat (johnsonRel (α := α) (k := k)) (Fin.last k) *ᵥ (v ∘ (kneserVertexEquiv α k).symm) =
      μ • (v ∘ (kneserVertexEquiv α k).symm) := by
  rw [adjMatrix_kneserGraph_eq_submatrix hk, submatrix_mulVec_equiv] at hv
  funext A
  simpa using congrFun hv ((kneserVertexEquiv α k).symm A)

end TauCeti
