/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Blocks
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Support

/-!
# Connected components of the diagram under matrix mutation

For a skew-symmetrizable integer matrix `B`, the diagram graph `diagramGraph B.cartanCompanion`
has an edge between distinct `i` and `j` precisely when `B i j ≠ 0`
(`Matrix.IsSkewSymmetrizer.diagramGraph_cartanCompanion_adj_iff`). Mutation never creates an
entry between vertices in distinct connected components of this graph, and it is invertible, so
it preserves the reachability relation. Hence connectedness of the diagram is an invariant of the
mutation class, and the connected components of `B` and of any matrix in its mutation class are
canonically equivalent, with the same supports.

A mutation word yields a finite-type Cartan companion exactly when the index set is finite and
each connected component admits such a word. The component words combine because entries between
distinct components vanish.

## Main results

* `Matrix.IsSkewSymmetrizer.matrixMutation_apply_eq_zero_of_not_reachable`: mutation keeps the
  entries between distinct components zero.
* `Matrix.IsSkewSymmetrizer.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff`:
  matrix mutation preserves `Reachable` on `diagramGraph B.cartanCompanion`.
* `Matrix.IsSkewSymmetrizer.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff`:
  matrix mutation preserves connectedness of `diagramGraph B.cartanCompanion`.
* `Matrix.IsSkewSymmetrizer.connectedComponentEquivMatrixMutationWord`: the equivalence of
  connected components along a mutation word, which preserves supports in both directions.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1.
-/

public section

open Matrix TauCeti

namespace Matrix.IsSkewSymmetrizer

section Components

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

/-- Mutating at `k` leaves zero every entry between vertices in distinct connected components of
`diagramGraph B.cartanCompanion`. -/
theorem matrixMutation_apply_eq_zero_of_not_reachable (h : B.IsSkewSymmetrizer s)
    {i j : K} (hnot : ¬(diagramGraph B.cartanCompanion).Reachable i j) (k : K) :
    matrixMutation (Function.Embedding.refl K) B k i j = 0 := by
  have hBij : B i j = 0 := h.apply_eq_zero_of_not_reachable hnot
  have hmul_zero : B i k = 0 ∨ B k j = 0 := by
    by_contra! hne
    have hik : (diagramGraph B.cartanCompanion).Adj i k :=
      h.diagramGraph_cartanCompanion_adj_iff.mpr hne.1
    have hkj : (diagramGraph B.cartanCompanion).Adj k j :=
      h.diagramGraph_cartanCompanion_adj_iff.mpr hne.2
    exact hnot (hik.reachable.trans hkj.reachable)
  rcases hmul_zero with h0 | h0
  · obtain rfl | hik := eq_or_ne i k
    · rw [matrixMutation_refl_apply_row, hBij, neg_zero]
    · rw [matrixMutation_apply_of_apply_col_eq_zero (row := Function.Embedding.refl K)
        (by rwa [Function.Embedding.refl_apply]) h0, hBij]
  · obtain rfl | hjk := eq_or_ne j k
    · rw [matrixMutation_apply_col, hBij, neg_zero]
    · rw [matrixMutation_apply_of_apply_row_eq_zero (row := Function.Embedding.refl K) hjk
        (by rwa [Function.Embedding.refl_apply]), hBij]

private theorem reachable_of_matrixMutation_reachable (h : B.IsSkewSymmetrizer s)
    (k : K) {i j : K}
    (hr : (diagramGraph
      (matrixMutation (Function.Embedding.refl K) B k).cartanCompanion).Reachable i j) :
    (diagramGraph B.cartanCompanion).Reachable i j := by
  refine hr.of_forall_adj_reachable fun a b hab ↦ ?_
  by_contra hnot
  exact (h.matrixMutation k).diagramGraph_cartanCompanion_adj_iff.mp hab
    (h.matrixMutation_apply_eq_zero_of_not_reachable hnot k)

/-- Single-step mutation preserves reachability in `diagramGraph B.cartanCompanion`. -/
theorem diagramGraph_cartanCompanion_matrixMutation_reachable_iff (h : B.IsSkewSymmetrizer s)
    (k i j : K) :
    (diagramGraph (matrixMutation (Function.Embedding.refl K) B k).cartanCompanion).Reachable i j ↔
      (diagramGraph B.cartanCompanion).Reachable i j := by
  refine ⟨reachable_of_matrixMutation_reachable h k, fun hr ↦ ?_⟩
  have hinv := reachable_of_matrixMutation_reachable (h.matrixMutation k) k (i := i) (j := j)
  rw [matrixMutation_matrixMutation] at hinv
  exact hinv hr

/-- Every mutation word preserves reachability in `diagramGraph B.cartanCompanion`. -/
theorem diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff (h : B.IsSkewSymmetrizer s)
    (w : List K) (i j : K) :
    (diagramGraph
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).Reachable i j ↔
      (diagramGraph B.cartanCompanion).Reachable i j := by
  induction w generalizing B with
  | nil => simp
  | cons k w ih =>
    simp [matrixMutationWord_cons, ih (h.matrixMutation k),
      h.diagramGraph_cartanCompanion_matrixMutation_reachable_iff k i j]

/-- Connectedness of `diagramGraph B.cartanCompanion` is invariant under mutation words. -/
theorem connected_diagramGraph_cartanCompanion_matrixMutationWord_iff (h : B.IsSkewSymmetrizer s)
    (w : List K) :
    (diagramGraph
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).Connected ↔
      (diagramGraph B.cartanCompanion).Connected := by
  simp only [SimpleGraph.connected_iff]
  exact and_congr
    (forall₂_congr fun i j ↦ h.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff w i j)
    Iff.rfl

/-- Connected component equivalence induced by a mutation word: both graphs have the same
reachability relation, so their quotients agree. -/
def connectedComponentEquivMatrixMutationWord (h : B.IsSkewSymmetrizer s) (w : List K) :
    (diagramGraph B.cartanCompanion).ConnectedComponent ≃
      (diagramGraph
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).ConnectedComponent :=
  (diagramGraph B.cartanCompanion).connectedComponentEquivOfReachableEq <| funext₂ fun a b ↦
    propext (h.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff w a b).symm

/-- The word component equivalence sends the component of `a` to the component of `a`. -/
@[simp]
theorem connectedComponentEquivMatrixMutationWord_mk (h : B.IsSkewSymmetrizer s)
    (w : List K) (a : K) :
    h.connectedComponentEquivMatrixMutationWord w
        ((diagramGraph B.cartanCompanion).connectedComponentMk a) =
      (diagramGraph
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).connectedComponentMk
          a :=
  SimpleGraph.connectedComponentEquivOfReachableEq_mk _ _ a

/-- The word component equivalence preserves supports. -/
@[simp]
theorem supp_connectedComponentEquivMatrixMutationWord (h : B.IsSkewSymmetrizer s)
    (w : List K) (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    (h.connectedComponentEquivMatrixMutationWord w C).supp = C.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq _ _ C

/-- The inverse word component equivalence sends the component of `a` to the component of `a`. -/
@[simp]
theorem connectedComponentEquivMatrixMutationWord_symm_mk (h : B.IsSkewSymmetrizer s)
    (w : List K) (a : K) :
    (h.connectedComponentEquivMatrixMutationWord w).symm
        ((diagramGraph
          (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).connectedComponentMk
            a) =
      (diagramGraph B.cartanCompanion).connectedComponentMk a :=
  SimpleGraph.connectedComponentEquivOfReachableEq_symm_mk _ _ a

/-- The inverse word component equivalence preserves supports. -/
@[simp]
theorem supp_connectedComponentEquivMatrixMutationWord_symm (h : B.IsSkewSymmetrizer s)
    (w : List K)
    (D : (diagramGraph
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).ConnectedComponent) :
    ((h.connectedComponentEquivMatrixMutationWord w).symm D).supp = D.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq_symm _ _ D

end Components

end Matrix.IsSkewSymmetrizer

/-- Mutation words preserve connectedness for skew-symmetrizable exchange matrices. -/
theorem Matrix.IsSkewSymmetrizable.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff
    {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} (h : B.IsSkewSymmetrizable) (w : List K) :
    (diagramGraph
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).Connected ↔
      (diagramGraph B.cartanCompanion).Connected := by
  obtain ⟨_, hs⟩ := isSkewSymmetrizable_iff.mp h
  exact hs.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff w

namespace Matrix.IsSkewSymmetrizable

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ}

/-- Entries between different connected components of the diagram vanish. -/
theorem apply_eq_zero_of_connectedComponentMk_ne (h : B.IsSkewSymmetrizable) (i j : K)
    (hne : (diagramGraph B.cartanCompanion).connectedComponentMk i ≠
      (diagramGraph B.cartanCompanion).connectedComponentMk j) : B i j = 0 :=
  (isSkewSymmetrizable_iff.mp h).choose_spec.apply_eq_zero_of_connectedComponentMk_ne hne

/-- Mutation to finite type can be tested independently on each connected component. -/
theorem exists_isFiniteType_cartanCompanion_iff_finite_and_forall_connectedComponent
    (h : B.IsSkewSymmetrizable) :
    (∃ w : List K, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) ↔
      Finite K ∧ ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
        ∃ w : List C.supp, IsFiniteType
          (matrixMutationWord (Function.Embedding.refl C.supp)
            (B.submatrix Subtype.val Subtype.val) w).cartanCompanion :=
  exists_isFiniteType_cartanCompanion_iff_finite_and_forall_fiber
    h.apply_eq_zero_of_connectedComponentMk_ne

theorem finite_of_exists_isFiniteType (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) : Finite K :=
  (h.exists_isFiniteType_cartanCompanion_iff_finite_and_forall_connectedComponent.mp hft).1

theorem exists_isFiniteType_component (h : B.IsSkewSymmetrizable)
    (hft : ∃ w : List K, IsFiniteType
      (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    ∃ w : List C.supp, IsFiniteType (matrixMutationWord (Function.Embedding.refl C.supp)
      (B.submatrix Subtype.val Subtype.val) w).cartanCompanion :=
  (h.exists_isFiniteType_cartanCompanion_iff_finite_and_forall_connectedComponent.mp hft).2 C

/-- The Cartan companion of a component block has connected diagram. -/
theorem connected_diagramGraph_cartanCompanion_component
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    (diagramGraph (B.submatrix (fun x : C.supp ↦ x.val)
      Subtype.val).cartanCompanion).Connected := by
  rw [Matrix.cartanCompanion_submatrix _ Subtype.val_injective,
    diagramGraph_submatrix Subtype.val_injective]
  exact C.connected_toSimpleGraph

end Matrix.IsSkewSymmetrizable
