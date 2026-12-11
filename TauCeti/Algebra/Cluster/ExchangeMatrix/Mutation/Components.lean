/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import Mathlib.Data.Matrix.Block

import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Ring

/-!
# Connected components and block decomposition under matrix mutation

For a skew-symmetrizable integer matrix `B`, the diagram graph `diagramGraph B.cartanCompanion`
has an edge between distinct `i` and `j` precisely when `B i j ≠ 0`. Matrix mutation preserves the
connectedness relation `Reachable` on this graph, and each connected component mutates independently
via restriction (`Matrix.submatrix`) while all cross-component entries remain zero.

Regrouping the index type along Mathlib's `SimpleGraph.verticesEquivSigmaConnectedComponent` turns
`B` into a block-diagonal matrix `Matrix.blockDiagonal'` whose diagonal blocks have connected
diagrams. Consequently, `B.cartanCompanion` (or a matrix in `[B]`) is of finite type if and only if
`K` is finite and every connected component block is of finite type.

## Main results

* `Matrix.IsSkewSymmetrizer.diagramGraph_cartanCompanion_eq_fromRel`:
  `diagramGraph B.cartanCompanion = SimpleGraph.fromRel (fun i j ↦ B i j ≠ 0)`.
* `Matrix.IsSkewSymmetrizer.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff`:
  matrix mutation preserves `Reachable` on `diagramGraph B.cartanCompanion`.
* `Matrix.IsSkewSymmetrizer.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff`:
  matrix mutation preserves connectedness of `diagramGraph B.cartanCompanion`.
* `Matrix.IsSkewSymmetrizer.submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'`:
  `B` is simultaneously permutation-equivalent to `Matrix.blockDiagonal'` of its connected
  component blocks.
* `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_forall_component`:
  arbitrary mutation words on the connected components assemble into a single mutation word on `K`.
* `Matrix.IsSkewSymmetrizer.isFiniteType_cartanCompanion_iff_forall_component` and
  `Matrix.IsSkewSymmetrizer.exists_isFiniteType_cartanCompanion_iff_forall_component`:
  finite type reduces to the connected components.
* `TauCeti.exists_equiv_range_matrixMutationWord_eq_iff`:
  equality of two mutation classes up to simultaneous relabelling reduces to reaching a relabelling
  of the initial matrix.
-/

public section

open Matrix TauCeti

namespace Matrix.IsSkewSymmetrizer

section Components

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

/-- The diagram graph of `B.cartanCompanion` is the nonzero-entry graph of `B`. -/
theorem diagramGraph_cartanCompanion_eq_fromRel (h : B.IsSkewSymmetrizer s) :
    diagramGraph B.cartanCompanion = SimpleGraph.fromRel (fun i j ↦ B i j ≠ 0) := by
  ext i j
  rw [diagramGraph_adj, h.fromRel_adj_iff]
  by_cases hij : i = j
  · subst hij
    simp [h.apply_self]
  · simp [hij, Ne.symm hij, h.apply_eq_zero_iff]

/-- Distinct vertices are adjacent in `diagramGraph B.cartanCompanion` iff `B i j ≠ 0`. -/
theorem diagramGraph_cartanCompanion_adj_iff (h : B.IsSkewSymmetrizer s) {i j : K} :
    (diagramGraph B.cartanCompanion).Adj i j ↔ B i j ≠ 0 := by
  rw [h.diagramGraph_cartanCompanion_eq_fromRel, h.fromRel_adj_iff]

/-- Mutating at `k` leaves zero every entry between vertices in distinct connected components of
`diagramGraph B.cartanCompanion`. -/
theorem matrixMutation_apply_eq_zero_of_not_reachable (h : B.IsSkewSymmetrizer s)
    {i j : K} (hnot : ¬(diagramGraph B.cartanCompanion).Reachable i j) (k : K) :
    matrixMutation (Function.Embedding.refl K) B k i j = 0 := by
  have hBij : B i j = 0 := by
    by_contra hne
    exact hnot (h.diagramGraph_cartanCompanion_adj_iff.mpr hne).reachable
  have hmul_zero : B i k = 0 ∨ B k j = 0 := by
    by_contra! hne
    have hik : (diagramGraph B.cartanCompanion).Adj i k :=
      h.diagramGraph_cartanCompanion_adj_iff.mpr hne.1
    have hkj : (diagramGraph B.cartanCompanion).Adj k j :=
      h.diagramGraph_cartanCompanion_adj_iff.mpr hne.2
    exact hnot (hik.reachable.trans hkj.reachable)
  simp only [matrixMutation_apply, Function.Embedding.refl_apply, hBij, neg_zero, zero_add]
  split_ifs with hif
  · rfl
  · rcases hmul_zero with h0 | h0 <;> simp [h0]

private theorem reachable_of_matrixMutation_reachable (h : B.IsSkewSymmetrizer s)
    (k : K) {i j : K}
    (hr : (diagramGraph
      (matrixMutation (Function.Embedding.refl K) B k).cartanCompanion).Reachable i j) :
    (diagramGraph B.cartanCompanion).Reachable i j := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons _ _ _ hab _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    by_contra hnot
    have h0 := h.matrixMutation_apply_eq_zero_of_not_reachable hnot k
    exact ((h.matrixMutation k).diagramGraph_cartanCompanion_adj_iff.mp hab) h0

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

/-- Every connected component of `diagramGraph B.cartanCompanion` induces a connected diagram
graph on its restricted exchange matrix. -/
theorem connected_diagramGraph_cartanCompanion_component
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    (diagramGraph
      (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion).Connected :=
  by
  rw [cartanCompanion_submatrix _ Subtype.val_injective,
    diagramGraph_submatrix Subtype.val_injective]
  exact C.connected_toSimpleGraph

/-- Partitioning `K` along `SimpleGraph.verticesEquivSigmaConnectedComponent` puts `B` into
block-diagonal form `Matrix.blockDiagonal'` with connected blocks. -/
theorem submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'
    [DecidableEq (diagramGraph B.cartanCompanion).ConnectedComponent]
    (h : B.IsSkewSymmetrizer s) :
    B.submatrix (diagramGraph B.cartanCompanion).verticesEquivSigmaConnectedComponent.symm
        (diagramGraph B.cartanCompanion).verticesEquivSigmaConnectedComponent.symm =
      Matrix.blockDiagonal' fun C : (diagramGraph B.cartanCompanion).ConnectedComponent ↦
        B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) := by
  ext ⟨C₁, x₁⟩ ⟨C₂, x₂⟩
  simp only [submatrix_apply, SimpleGraph.verticesEquivSigmaConnectedComponent_symm_apply,
    blockDiagonal'_apply]
  split_ifs with hC
  · subst hC; rfl
  · by_contra hne
    have hadj : (diagramGraph B.cartanCompanion).Adj x₁.val x₂.val :=
      h.diagramGraph_cartanCompanion_adj_iff.mpr hne
    have hx₁ : (diagramGraph B.cartanCompanion).connectedComponentMk x₁.val = C₁ := x₁.property
    have hx₂ : (diagramGraph B.cartanCompanion).connectedComponentMk x₂.val = C₂ := x₂.property
    exact hC (hx₁.symm.trans ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      hadj).trans hx₂))

/-- Connected component equivalence induced by a mutation word. -/
def connectedComponentEquivMatrixMutationWord (h : B.IsSkewSymmetrizer s) (w : List K) :
    (diagramGraph B.cartanCompanion).ConnectedComponent ≃
      (diagramGraph
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).ConnectedComponent
    where
  toFun := Quot.map id fun a b hr ↦
    (h.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff w a b).mpr hr
  invFun := Quot.map id fun a b hr ↦
    (h.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff w a b).mp hr
  left_inv := by rintro ⟨a⟩; rfl
  right_inv := by rintro ⟨a⟩; rfl

@[simp]
theorem connectedComponentEquivMatrixMutationWord_mk (h : B.IsSkewSymmetrizer s)
    (w : List K) (a : K) :
    h.connectedComponentEquivMatrixMutationWord w
        ((diagramGraph B.cartanCompanion).connectedComponentMk a) =
      (diagramGraph
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion).connectedComponentMk
          a := (rfl)

theorem mem_supp_connectedComponentEquivMatrixMutationWord (h : B.IsSkewSymmetrizer s)
    (w : List K) (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (a : K) :
    a ∈ (h.connectedComponentEquivMatrixMutationWord w C).supp ↔ a ∈ C.supp := by
  induction C using SimpleGraph.ConnectedComponent.ind with | h b =>
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
    connectedComponentEquivMatrixMutationWord_mk, SimpleGraph.ConnectedComponent.eq]
  exact h.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff w a b

/-- Mutating at `k ∈ C.supp` commutes with restricting to the component `C`. -/
theorem submatrix_matrixMutation_component_of_mem
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (k : C.supp) :
    (matrixMutation (Function.Embedding.refl K) B k.val).submatrix
        (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
      matrixMutation (Function.Embedding.refl C.supp)
        (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)) k :=
  (matrixMutation_submatrix (row := Function.Embedding.refl K)
    (row' := Function.Embedding.refl C.supp) Subtype.val_injective (fun _ ↦ rfl) B k).symm

/-- Mutating at `k ∉ C.supp` fixes the component `C` block. -/
theorem submatrix_matrixMutation_component_of_notMem (h : B.IsSkewSymmetrizer s)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) {k : K} (hk : k ∉ C.supp) :
    (matrixMutation (Function.Embedding.refl K) B k).submatrix
        (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
      B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) := by
  ext i j
  have hnot_i : ¬(diagramGraph B.cartanCompanion).Reachable i.val k := fun hr ↦ by
    apply hk
    have hci : (diagramGraph B.cartanCompanion).connectedComponentMk i.val = C := i.property
    have hik : (diagramGraph B.cartanCompanion).connectedComponentMk i.val =
        (diagramGraph B.cartanCompanion).connectedComponentMk k :=
      SimpleGraph.ConnectedComponent.sound hr
    exact hik.symm.trans hci
  have hBik : B i.val k = 0 := by
    by_contra hne
    exact hnot_i (h.diagramGraph_cartanCompanion_adj_iff.mpr hne).reachable
  have hi_ne : i.val ≠ k := fun heq ↦ hk (heq ▸ i.property)
  have hj_ne : j.val ≠ k := fun heq ↦ hk (heq ▸ j.property)
  simp [matrixMutation_apply, hi_ne, hj_ne, hBik]

open scoped Classical in
/-- Restrict a mutation word on `K` to the vertices lying in component `C`. -/
noncomputable def filterComponentWord
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (w : List K) : List C.supp :=
  w.filterMap fun k ↦ if hk : k ∈ C.supp then some ⟨k, hk⟩ else none

private theorem filterComponentWord_nil (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    filterComponentWord C [] = [] := rfl

open scoped Classical in
private theorem filterComponentWord_cons (C : (diagramGraph B.cartanCompanion).ConnectedComponent)
    (k : K) (w : List K) :
    filterComponentWord C (k :: w) =
      if hk : k ∈ C.supp then ⟨k, hk⟩ :: filterComponentWord C w else filterComponentWord C w := by
  by_cases hk : k ∈ C.supp
  · rw [filterComponentWord, List.filterMap_cons]
    simp only [hk, ↓reduceDIte]
    rfl
  · rw [filterComponentWord, List.filterMap_cons]
    simp only [hk, ↓reduceDIte]
    rfl

private def suppEquivOfEq {s t : Set K} (h : s = t) : s ≃ t where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun x := ⟨x.val, h.symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
private theorem map_filterComponentWord_suppEquivOfEq
    {C₁ : (diagramGraph B.cartanCompanion).ConnectedComponent}
    {B' : Matrix K K ℤ} {C₂ : (diagramGraph B'.cartanCompanion).ConnectedComponent}
    (hsupp : C₁.supp = C₂.supp) (w : List K) :
    (filterComponentWord C₁ w).map (suppEquivOfEq hsupp) = filterComponentWord C₂ w := by
  induction w with
  | nil => simp [filterComponentWord_nil]
  | cons a w ih =>
    rw [filterComponentWord_cons, filterComponentWord_cons]
    by_cases ha : a ∈ C₂.supp
    · have ha' : a ∈ C₁.supp := hsupp ▸ ha
      simp only [ha, ha', ↓reduceDIte, List.map_cons, ih]
      rfl
    · have ha' : a ∉ C₁.supp := hsupp ▸ ha
      simp only [ha, ha', ↓reduceDIte, ih]

open scoped Classical in
private theorem submatrix_matrixMutationWord_component_step (h : B.IsSkewSymmetrizer s)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (k : K) (w : List K)
    (hstep : ∀ C' : (diagramGraph
        (matrixMutation (Function.Embedding.refl K) B k).cartanCompanion).ConnectedComponent,
      ((matrixMutationWord (Function.Embedding.refl K)
          (matrixMutation (Function.Embedding.refl K) B k) w).submatrix
          (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val)) =
        matrixMutationWord (Function.Embedding.refl C'.supp)
          ((matrixMutation (Function.Embedding.refl K) B k).submatrix
            (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val))
          (filterComponentWord C' w)) :
    let B₁ := matrixMutation (Function.Embedding.refl K) B k
    (matrixMutationWord (Function.Embedding.refl K) B₁ w).submatrix
        (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
      matrixMutationWord (Function.Embedding.refl C.supp)
        (B₁.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val))
        (filterComponentWord C w) := by
  intro B₁
  let C' : (diagramGraph B₁.cartanCompanion).ConnectedComponent :=
    Quot.map id (fun a b hr ↦
      (h.diagramGraph_cartanCompanion_matrixMutation_reachable_iff k a b).mpr hr) C
  have hsupp : C'.supp = C.supp := by
    induction C using SimpleGraph.ConnectedComponent.ind with | h b =>
    ext a
    simp only [C', SimpleGraph.ConnectedComponent.mem_supp_iff]
    -- Rewrite quotient component equality into reachability on `B₁` and `B`.
    change (diagramGraph B₁.cartanCompanion).connectedComponentMk a =
        (diagramGraph B₁.cartanCompanion).connectedComponentMk b ↔
      (diagramGraph B.cartanCompanion).connectedComponentMk a =
        (diagramGraph B.cartanCompanion).connectedComponentMk b
    simp only [SimpleGraph.ConnectedComponent.eq]
    exact h.diagramGraph_cartanCompanion_matrixMutation_reachable_iff k a b
  let eC : C'.supp ≃ C.supp := suppEquivOfEq hsupp
  have hmap' : (filterComponentWord C w).map eC.symm = filterComponentWord C' w := by
    rw [← map_filterComponentWord_suppEquivOfEq hsupp w, List.map_map]; simp [eC]
  have hsub_eq :
      ((matrixMutationWord (Function.Embedding.refl K) B₁ w).submatrix
          (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val)).submatrix eC.symm eC.symm =
        (matrixMutationWord (Function.Embedding.refl K) B₁ w).submatrix
          (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) := by
    ext i j; simp [eC, suppEquivOfEq]
  have hblock :
      (B₁.submatrix (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val)).submatrix
          eC.symm eC.symm =
        B₁.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) := by
    ext i j; simp [eC, suppEquivOfEq]
  have hmw :
      matrixMutationWord (Function.Embedding.refl C.supp)
          ((B₁.submatrix (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val)).submatrix
            eC.symm eC.symm) (filterComponentWord C w) =
        (matrixMutationWord (Function.Embedding.refl C'.supp)
            (B₁.submatrix (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val))
            ((filterComponentWord C w).map eC.symm)).submatrix eC.symm eC.symm := by
    have h0 := matrixMutationWord_submatrix (row := Function.Embedding.refl C'.supp)
      (row' := Function.Embedding.refl C.supp) eC.symm.injective (fun _ ↦ rfl)
      (B₁.submatrix (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val))
      (filterComponentWord C w)
    simp only [Function.Embedding.refl_apply] at h0
    exact h0
  rw [← hsub_eq, hstep C', ← hmap', ← hmw, hblock]

open scoped Classical in
/-- Restricting a mutated matrix to component `C` is mutating that component along the filtered
subword. -/
theorem submatrix_matrixMutationWord_component (h : B.IsSkewSymmetrizer s)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (w : List K) :
    (matrixMutationWord (Function.Embedding.refl K) B w).submatrix
        (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
      matrixMutationWord (Function.Embedding.refl C.supp)
        (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val))
        (filterComponentWord C w) := by
  induction w generalizing B C with
  | nil => simp [filterComponentWord_nil]
  | cons k w ih =>
    rw [matrixMutationWord_cons, submatrix_matrixMutationWord_component_step h C k w
      (fun C' ↦ ih (h.matrixMutation k) C'), filterComponentWord_cons]
    by_cases hk : k ∈ C.supp
    · simp only [hk, ↓reduceDIte, matrixMutationWord_cons]
      rw [submatrix_matrixMutation_component_of_mem C ⟨k, hk⟩]
    · simp only [hk, ↓reduceDIte]
      rw [submatrix_matrixMutation_component_of_notMem h C hk]

open scoped Classical in
private theorem filterComponentWord_append (C : (diagramGraph B.cartanCompanion).ConnectedComponent)
    (u v : List K) :
    filterComponentWord C (u ++ v) = filterComponentWord C u ++ filterComponentWord C v := by
  induction u with
  | nil => simp [filterComponentWord_nil]
  | cons a u ih =>
    rw [List.cons_append, filterComponentWord_cons, filterComponentWord_cons]
    by_cases ha : a ∈ C.supp
    · simp only [ha, ↓reduceDIte, List.cons_append, ih]
    · simp only [ha, ↓reduceDIte, ih]

open scoped Classical in
private theorem filterComponentWord_map_val
    (C D : (diagramGraph B.cartanCompanion).ConnectedComponent) (w : List D.supp) :
    filterComponentWord C (w.map Subtype.val) =
      if hCD : D = C then w.map (Equiv.cast (by rw [hCD])) else [] := by
  induction w with
  | nil => simp [filterComponentWord_nil]
  | cons x w ih =>
    rw [List.map_cons, filterComponentWord_cons]
    by_cases hCD : D = C
    · subst hCD
      simp only [x.property, ↓reduceDIte, ih, List.map_cons]
      rfl
    · have hx : x.val ∉ C.supp := fun hmem ↦ hCD (x.property.symm.trans hmem)
      simp only [hx, hCD, ↓reduceDIte, ih]

open scoped Classical in
private theorem filterComponentWord_flatMap_val_of_notMem
    (wC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, List C.supp)
    (l : List (diagramGraph B.cartanCompanion).ConnectedComponent)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (hCl : C ∉ l) :
    filterComponentWord C (l.flatMap fun D ↦ (wC D).map Subtype.val) = [] := by
  induction l with
  | nil => simp [filterComponentWord_nil]
  | cons D l ih =>
    rw [List.mem_cons, not_or] at hCl
    simp only [List.flatMap_cons, filterComponentWord_append, filterComponentWord_map_val,
      Ne.symm hCl.1, ↓reduceDIte, List.nil_append]
    exact ih hCl.2

open scoped Classical in
private theorem filterComponentWord_flatMap_val
    (wC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, List C.supp)
    (l : List (diagramGraph B.cartanCompanion).ConnectedComponent) (hl : l.Nodup)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (hCl : C ∈ l) :
    filterComponentWord C (l.flatMap fun D ↦ (wC D).map Subtype.val) = wC C := by
  induction l with
  | nil => contradiction
  | cons D l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, filterComponentWord_append, filterComponentWord_map_val]
    rcases List.mem_cons.mp hCl with rfl | hmem
    · simp only [↓reduceDIte, filterComponentWord_flatMap_val_of_notMem wC l C hl.1,
        List.append_nil, Equiv.cast_refl, Equiv.coe_refl, List.map_id]
    · have hne : D ≠ C := fun h ↦ hl.1 (h ▸ hmem)
      simp only [hne, ↓reduceDIte, List.nil_append]
      exact ih hl.2 hmem

/-- Given a mutation word on each connected component of `diagramGraph B.cartanCompanion`, there is
a single mutation word on `K` realizing all of them simultaneously. -/
theorem exists_matrixMutationWord_forall_component [Finite K] (h : B.IsSkewSymmetrizer s)
    (wC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, List C.supp) :
    ∃ w : List K, ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
      (matrixMutationWord (Function.Embedding.refl K) B w).submatrix
          (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
        matrixMutationWord (Function.Embedding.refl C.supp)
          (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)) (wC C) := by
  classical
  let _ := Fintype.ofFinite (diagramGraph B.cartanCompanion).ConnectedComponent
  refine ⟨Finset.univ.toList.flatMap fun D ↦ (wC D).map Subtype.val, fun C ↦ ?_⟩
  rw [submatrix_matrixMutationWord_component h C,
    filterComponentWord_flatMap_val wC Finset.univ.toList Finset.univ.nodup_toList C
      (Finset.mem_toList.mpr (Finset.mem_univ C))]

end Components

section FiniteTypeComponents

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

private theorem isHermitian_componentSymmetrization (h : B.IsSkewSymmetrizer s)
    (dC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, C.supp → ℚ)
    (hpdC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
      (Matrix.of fun i j : C.supp ↦ dC C i *
        ((B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion
          i j : ℚ)).PosDef) :
    (Matrix.of fun i j : K ↦
      dC ((diagramGraph B.cartanCompanion).connectedComponentMk i) ⟨i, rfl⟩ *
        (B.cartanCompanion i j : ℚ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  by_cases hcomp : (diagramGraph B.cartanCompanion).connectedComponentMk i =
      (diagramGraph B.cartanCompanion).connectedComponentMk j
  · set C := (diagramGraph B.cartanCompanion).connectedComponentMk j
    have hi : i ∈ C.supp := hcomp
    have hsym := (hpdC C).isHermitian.apply ⟨i, hi⟩ ⟨j, rfl⟩
    simp only [Matrix.of_apply, star_trivial, cartanCompanion_submatrix _ Subtype.val_injective,
      Matrix.submatrix_apply] at hsym
    have hd_eq : ∀ {C' : (diagramGraph B.cartanCompanion).ConnectedComponent},
        C' = C → ∀ (h1 : i ∈ C'.supp) (h2 : i ∈ C.supp), dC C' ⟨i, h1⟩ = dC C ⟨i, h2⟩ := by
      rintro _ rfl _ _; rfl
    rw [hsym, ← hd_eq hcomp rfl hi]
  · have hij : i ≠ j := fun h' ↦ hcomp (congrArg _ h')
    have hBij : B i j = 0 := by
      by_contra hne
      exact hcomp (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (h.diagramGraph_cartanCompanion_adj_iff.mpr hne))
    have hBji : B j i = 0 := h.apply_eq_zero_iff.mp hBij
    simp [hij, hij.symm, hBij, hBji]

open scoped Classical in
private theorem dotProduct_mulVec_componentSymmetrization [Fintype K] (h : B.IsSkewSymmetrizer s)
    (dC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, C.supp → ℚ)
    (x : K → ℚ) :
    star x ⬝ᵥ ((Matrix.of fun i j ↦
        dC ((diagramGraph B.cartanCompanion).connectedComponentMk i) ⟨i, rfl⟩ *
          (B.cartanCompanion i j : ℚ)) *ᵥ x) =
      ∑ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
        star (fun i : C.supp ↦ x i.val) ⬝ᵥ ((Matrix.of fun i j : C.supp ↦ dC C i *
          ((B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion
            i j : ℚ)) *ᵥ (fun i : C.supp ↦ x i.val)) := by
  let e := (diagramGraph B.cartanCompanion).verticesEquivSigmaConnectedComponent
  have he (i : K) : e i = ⟨(diagramGraph B.cartanCompanion).connectedComponentMk i, ⟨i, rfl⟩⟩ := rfl
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
  rw [Fintype.sum_equiv e _
    (fun p ↦ ∑ q : Σ D : (diagramGraph B.cartanCompanion).ConnectedComponent, D.supp,
      x p.snd.val * (dC p.fst p.snd * (B.cartanCompanion p.snd.val q.snd.val : ℚ) * x q.snd.val))
    fun i ↦ by
      rw [he i, Fintype.sum_equiv e _
        (fun q ↦ x i *
          (dC ((diagramGraph B.cartanCompanion).connectedComponentMk i) ⟨i, rfl⟩ *
            (B.cartanCompanion i q.snd.val : ℚ) * x q.snd.val))
        fun j ↦ by rw [he j]]
      rfl]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single C]
  · simp [cartanCompanion_submatrix _ Subtype.val_injective]
  · intro D _ hDC
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : B i.val j.val = 0 := by
      by_contra hne
      have hmk := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (h.diagramGraph_cartanCompanion_adj_iff.mpr hne)
      exact hDC (j.property.symm.trans (hmk.symm.trans i.property))
    have hij : i.val ≠ j.val := fun heq ↦ hDC (j.property.symm.trans (heq ▸ i.property))
    simp [hij, hnot]
  · intro hC; exact absurd (Finset.mem_univ C) hC

/-- On a finite index type, `B.cartanCompanion` is of finite type iff every connected component
block's Cartan companion is of finite type. -/
theorem isFiniteType_cartanCompanion_iff_forall_component [Finite K] (h : B.IsSkewSymmetrizer s) :
    TauCeti.IsFiniteType B.cartanCompanion ↔
      ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
        TauCeti.IsFiniteType
          (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion := by
  classical
  refine ⟨fun hft C ↦ ?_, fun hftC ↦ ?_⟩
  · rw [cartanCompanion_submatrix _ Subtype.val_injective]
    exact hft.submatrix Subtype.val_injective
  · let _ := Fintype.ofFinite K
    choose dC hdC_pos hpdC using fun C ↦ (hftC C).exists_symmetrizer
    let G := diagramGraph B.cartanCompanion
    let d : K → ℚ := fun i ↦ dC (G.connectedComponentMk i) ⟨i, rfl⟩
    refine isFiniteType_of B.cartanCompanion_apply_self
      (fun _ _ hij ↦ B.cartanCompanion_nonpos_of_ne hij) (d := d)
      (fun i ↦ hdC_pos (G.connectedComponentMk i) ⟨i, rfl⟩) ?_
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_componentSymmetrization h dC hpdC) fun x hx ↦ ?_
    rw [dotProduct_mulVec_componentSymmetrization h dC x]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    let xC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, C.supp → ℚ :=
      fun C i ↦ x i.val
    refine Finset.sum_pos' (fun C _ ↦ (hpdC C).posSemidef.dotProduct_mulVec_nonneg (xC C))
      ⟨(diagramGraph B.cartanCompanion).connectedComponentMk i₀, Finset.mem_univ _,
        (hpdC _).dotProduct_mulVec_pos ?_⟩
    exact Function.ne_iff.mpr ⟨⟨i₀, rfl⟩, hi₀⟩

/-- Some matrix in the mutation class of `B` has a finite-type Cartan companion iff `K` is finite
and each connected component block reaches a finite-type Cartan companion. -/
theorem exists_isFiniteType_cartanCompanion_iff_forall_component (h : B.IsSkewSymmetrizer s) :
    (∃ w : List K, TauCeti.IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) ↔
      Finite K ∧ ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent,
        ∃ wC : List C.supp, TauCeti.IsFiniteType
          (matrixMutationWord (Function.Embedding.refl C.supp)
            (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val))
            wC).cartanCompanion := by
  constructor
  · rintro ⟨w, hw⟩
    have : Finite K := hw.finite
    refine ⟨‹Finite K›, fun C ↦ ⟨filterComponentWord C w, ?_⟩⟩
    rw [← submatrix_matrixMutationWord_component h C w,
      cartanCompanion_submatrix _ Subtype.val_injective]
    exact hw.submatrix Subtype.val_injective
  · rintro ⟨_, hwC⟩
    choose wC hwC_ft using hwC
    obtain ⟨w, hw⟩ := h.exists_matrixMutationWord_forall_component wC
    refine ⟨w, (isFiniteType_cartanCompanion_iff_forall_component (h.matrixMutationWord w)).mpr
      fun C' ↦ ?_⟩
    let C := (h.connectedComponentEquivMatrixMutationWord w).symm C'
    have hsupp : C'.supp = C.supp := by
      have hC' : C' = h.connectedComponentEquivMatrixMutationWord w C :=
        ((h.connectedComponentEquivMatrixMutationWord w).apply_symm_apply C').symm
      rw [hC']
      ext a
      exact h.mem_supp_connectedComponentEquivMatrixMutationWord w C a
    let e : C'.supp ≃ C.supp := suppEquivOfEq hsupp
    have hsub :
        ((matrixMutationWord (Function.Embedding.refl K) B w).submatrix
            (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val)).cartanCompanion =
          ((matrixMutationWord (Function.Embedding.refl K) B w).submatrix
            (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion.submatrix e e := by
      rw [← cartanCompanion_submatrix _ e.injective]
      rfl
    rw [hsub, hw C]
    exact (hwC_ft C).submatrix e.injective

end FiniteTypeComponents

end Matrix.IsSkewSymmetrizer

namespace TauCeti

section ClassEquiv

variable {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]

/-- Two square integer matrix mutation classes agree up to simultaneous relabelling iff `B₁` equals
a simultaneous relabelling of some mutation of `B₂`. -/
theorem exists_equiv_range_matrixMutationWord_eq_iff (B₁ : Matrix K₁ K₁ ℤ) (B₂ : Matrix K₂ K₂ ℤ) :
    (∃ e : K₁ ≃ K₂, Set.range (matrixMutationWord (Function.Embedding.refl K₁) B₁) =
        (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
          Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂)) ↔
      ∃ (e : K₁ ≃ K₂) (w : List K₂),
        B₁ = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e e := by
  have hsub (e : K₁ ≃ K₂) (M : Matrix K₂ K₂ ℤ) (v : List K₁) :
      matrixMutationWord (Function.Embedding.refl K₁) (M.submatrix e e) v =
        (matrixMutationWord (Function.Embedding.refl K₂) M (v.map e)).submatrix e e := by
    have h0 := matrixMutationWord_submatrix (row := Function.Embedding.refl K₂)
      (row' := Function.Embedding.refl K₁) e.injective (fun _ ↦ rfl) M v
    simp only [Function.Embedding.refl_apply] at h0
    exact h0
  constructor
  · rintro ⟨e, he⟩
    have hmem : B₁ ∈ (fun M : Matrix K₂ K₂ ℤ ↦ M.submatrix e e) ''
        Set.range (matrixMutationWord (Function.Embedding.refl K₂) B₂) := by
      rw [← he]
      exact ⟨[], matrixMutationWord_nil _ _⟩
    obtain ⟨_, ⟨w, rfl⟩, hB₁⟩ := hmem
    exact ⟨e, w, hB₁.symm⟩
  · rintro ⟨e, w, rfl⟩
    refine ⟨e, ?_⟩
    ext M
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨matrixMutationWord (Function.Embedding.refl K₂) B₂ (w ++ u.map e), ⟨_, rfl⟩, ?_⟩
      dsimp only
      rw [matrixMutationWord_append, ← hsub e]
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨(w.reverse ++ v).map e.symm, ?_⟩
      rw [hsub e]
      simp [List.map_map, Function.comp_def]

end ClassEquiv

end TauCeti
