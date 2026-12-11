/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Block

import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation
import TauCeti.Algebra.Cluster.ExchangeMatrix.Symmetrizer
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Connected components and block decomposition under matrix mutation

For a skew-symmetrizable integer matrix `B`, the diagram graph `diagramGraph B.cartanCompanion`
has an edge between distinct `i` and `j` precisely when `B i j ≠ 0`. Matrix mutation preserves the
connectedness relation `Reachable` on this graph, and each connected component mutates independently
via restriction (`Matrix.submatrix`) while all cross-component entries remain zero.

Regrouping the index type along Mathlib's `SimpleGraph.verticesEquivSigmaConnectedComponent` turns
`B` into a block-diagonal matrix `Matrix.blockDiagonal'` whose diagonal blocks have connected
diagrams. Consequently, on a finite index type `K`, `B.cartanCompanion` is of finite type if and
only if the Cartan companion of every connected component block is of finite type. Moreover, some
matrix in the mutation class of `B` has a finite-type Cartan companion if and only if `K` is finite
and the mutation class of each connected component block contains a matrix with a finite-type
Cartan companion.

## Main results

* `Matrix.IsSkewSymmetrizer.diagramGraph_cartanCompanion_matrixMutationWord_reachable_iff`:
  matrix mutation preserves `Reachable` on `diagramGraph B.cartanCompanion`.
* `Matrix.IsSkewSymmetrizer.connected_diagramGraph_cartanCompanion_matrixMutationWord_iff`:
  matrix mutation preserves connectedness of `diagramGraph B.cartanCompanion`.
* `Matrix.IsSkewSymmetrizer.submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'` and
  `TauCeti.ExchangeMatrix.submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'`:
  `B` is simultaneously permutation-equivalent to `Matrix.blockDiagonal'` of its connected
  component blocks.
* `TauCeti.filterWord`: the restriction of a word on `K` to the letters lying in a set `S`.
* `Matrix.IsSkewSymmetrizer.submatrix_matrixMutationWord_component`: restricting a mutated matrix
  to a connected component is mutating that component block along the restricted word.
* `Matrix.IsSkewSymmetrizer.exists_matrixMutationWord_forall_component`:
  arbitrary mutation words on the connected components assemble into a single mutation word on `K`.
* `Matrix.IsSkewSymmetrizer.isFiniteType_cartanCompanion_iff_forall_component` and
  `Matrix.IsSkewSymmetrizer.exists_isFiniteType_cartanCompanion_iff_forall_component`:
  finite type reduces to the connected components.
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

/-- Connected component equivalence induced by a single mutation: both graphs have the same
reachability relation, so their quotients agree. -/
def connectedComponentEquivMatrixMutation (h : B.IsSkewSymmetrizer s) (k : K) :
    (diagramGraph B.cartanCompanion).ConnectedComponent ≃
      (diagramGraph
        (matrixMutation (Function.Embedding.refl K) B k).cartanCompanion).ConnectedComponent :=
  (diagramGraph B.cartanCompanion).connectedComponentEquivOfReachableEq <| funext₂ fun a b ↦
    propext (h.diagramGraph_cartanCompanion_matrixMutation_reachable_iff k a b).symm

/-- The mutation component equivalence sends the component of `a` to the component of `a`. -/
@[simp]
theorem connectedComponentEquivMatrixMutation_mk (h : B.IsSkewSymmetrizer s) (k a : K) :
    h.connectedComponentEquivMatrixMutation k
        ((diagramGraph B.cartanCompanion).connectedComponentMk a) =
      (diagramGraph
        (matrixMutation (Function.Embedding.refl K) B k).cartanCompanion).connectedComponentMk
          a :=
  SimpleGraph.connectedComponentEquivOfReachableEq_mk _ _ a

/-- The mutation component equivalence preserves supports. -/
@[simp]
theorem supp_connectedComponentEquivMatrixMutation (h : B.IsSkewSymmetrizer s) (k : K)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    (h.connectedComponentEquivMatrixMutation k C).supp = C.supp :=
  SimpleGraph.supp_connectedComponentEquivOfReachableEq _ _ C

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
  · have hx₁ : (diagramGraph B.cartanCompanion).connectedComponentMk x₁.val = C₁ := x₁.property
    have hx₂ : (diagramGraph B.cartanCompanion).connectedComponentMk x₂.val = C₂ := x₂.property
    exact h.apply_eq_zero_of_connectedComponentMk_ne fun hmk ↦ hC (hx₁.symm.trans (hmk.trans hx₂))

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
  have hBik : B i.val k = 0 := h.apply_eq_zero_of_not_reachable hnot_i
  have hi_ne : i.val ≠ k := fun heq ↦ hk (heq ▸ i.property)
  have hj_ne : j.val ≠ k := fun heq ↦ hk (heq ▸ j.property)
  simp [matrixMutation_apply, hi_ne, hj_ne, hBik]

end Components

end Matrix.IsSkewSymmetrizer

namespace TauCeti

section FilterWord

variable {K : Type*}

open scoped Classical in
/-- Restrict a word on `K` to the letters lying in `S`, keeping their order. -/
noncomputable def filterWord (S : Set K) (w : List K) : List S :=
  w.filterMap fun k ↦ if hk : k ∈ S then some ⟨k, hk⟩ else none

/-- Restricting the empty word gives the empty word. -/
@[simp]
theorem filterWord_nil (S : Set K) : filterWord S [] = [] := by
  simp [filterWord]

open scoped Classical in
/-- Restricting `k :: w` to `S` keeps `k` exactly when `k ∈ S`. -/
@[simp]
theorem filterWord_cons (S : Set K) (k : K) (w : List K) :
    filterWord S (k :: w) =
      if hk : k ∈ S then ⟨k, hk⟩ :: filterWord S w else filterWord S w := by
  by_cases hk : k ∈ S
  · rw [filterWord, List.filterMap_cons]
    simp only [hk, ↓reduceDIte]
    rfl
  · rw [filterWord, List.filterMap_cons]
    simp only [hk, ↓reduceDIte]
    rfl

/-- A letter of `S` occurs in the restricted word iff it occurs in the original word. -/
@[simp]
theorem mem_filterWord {S : Set K} {w : List K} {x : S} : x ∈ filterWord S w ↔ (x : K) ∈ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [filterWord_cons, List.mem_cons]
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceDIte, List.mem_cons, ih, Subtype.ext_iff]
    · simp only [ha, ↓reduceDIte, ih, iff_or_self]
      rintro rfl
      exact absurd x.property ha

/-- Restricting to equal sets gives the same word, transported along `Set.equivOfEq`. -/
theorem map_filterWord_equivOfEq {S S' : Set K} (hS : S = S') (w : List K) :
    (filterWord S w).map (Set.equivOfEq hS) = filterWord S' w := by
  subst hS
  exact List.map_id _

/-- Restriction to `S` distributes over concatenation of words. -/
@[simp]
theorem filterWord_append (S : Set K) (u v : List K) :
    filterWord S (u ++ v) = filterWord S u ++ filterWord S v :=
  List.filterMap_append

/-- Restricting to `S` a word on a subset `T ⊆ S` gives that word, included into `S`. -/
theorem filterWord_map_val_of_subset {S T : Set K} (hTS : T ⊆ S) (w : List T) :
    filterWord S (w.map Subtype.val) = w.map (Set.inclusion hTS) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.map_cons, filterWord_cons, dite_eq_left (hTS x.property), ih,
      List.map_cons]

/-- Restricting to `S` a word on `S` gives back that word. -/
theorem filterWord_map_val (S : Set K) (w : List S) : filterWord S (w.map Subtype.val) = w := by
  rw [filterWord_map_val_of_subset subset_rfl, Set.inclusion_eq_id, List.map_id]

/-- Restricting to `S` a word on a set `T` disjoint from `S` gives the empty word. -/
theorem filterWord_map_val_of_disjoint {S T : Set K} (hST : Disjoint S T) (w : List T) :
    filterWord S (w.map Subtype.val) = [] := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.map_cons, filterWord_cons,
      dite_eq_right fun hx ↦ Set.disjoint_left.mp hST hx x.property, ih]

end FilterWord

section Restriction

variable {K : Type*} [DecidableEq K]

/-- Mutating at `k ∈ S` commutes with restricting to `S`. -/
theorem submatrix_val_matrixMutation_refl (S : Set K) (B : Matrix K K ℤ) (k : S) :
    (matrixMutation (Function.Embedding.refl K) B k.val).submatrix
        (fun x : S ↦ x.val) (fun x : S ↦ x.val) =
      matrixMutation (Function.Embedding.refl S)
        (B.submatrix (fun x : S ↦ x.val) (fun x : S ↦ x.val)) k :=
  (matrixMutation_submatrix (row := Function.Embedding.refl K)
    (row' := Function.Embedding.refl S) Subtype.val_injective (fun _ ↦ rfl) B k).symm

/-- Every connected component of `diagramGraph B.cartanCompanion` induces a connected diagram
graph on its restricted exchange matrix. -/
theorem connected_diagramGraph_cartanCompanion_component {B : Matrix K K ℤ}
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) :
    (diagramGraph
      (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion).Connected :=
  by
  rw [cartanCompanion_submatrix _ Subtype.val_injective,
    diagramGraph_submatrix Subtype.val_injective]
  exact C.connected_toSimpleGraph

end Restriction

end TauCeti

namespace Matrix.IsSkewSymmetrizer

section ComponentWords

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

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
          (filterWord C'.supp w)) :
    let B₁ := matrixMutation (Function.Embedding.refl K) B k
    (matrixMutationWord (Function.Embedding.refl K) B₁ w).submatrix
        (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
      matrixMutationWord (Function.Embedding.refl C.supp)
        (B₁.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val))
        (filterWord C.supp w) := by
  intro B₁
  let C' := h.connectedComponentEquivMatrixMutation k C
  have hsupp : C.supp = C'.supp := (h.supp_connectedComponentEquivMatrixMutation k C).symm
  rw [Matrix.submatrix_val_eq_submatrix_equivOfEq _ hsupp hsupp, hstep C',
    ← map_filterWord_equivOfEq hsupp w, ← matrixMutationWord_refl_submatrix_equiv,
    ← Matrix.submatrix_val_eq_submatrix_equivOfEq]

open scoped Classical in
/-- Restricting a mutated matrix to component `C` is mutating that component along the filtered
subword. -/
theorem submatrix_matrixMutationWord_component (h : B.IsSkewSymmetrizer s)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (w : List K) :
    (matrixMutationWord (Function.Embedding.refl K) B w).submatrix
        (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) =
      matrixMutationWord (Function.Embedding.refl C.supp)
        (B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val))
        (filterWord C.supp w) := by
  induction w generalizing B C with
  | nil => simp
  | cons k w ih =>
    rw [matrixMutationWord_cons, submatrix_matrixMutationWord_component_step h C k w
      (fun C' ↦ ih (h.matrixMutation k) C'), filterWord_cons]
    by_cases hk : k ∈ C.supp
    · simp only [hk, ↓reduceDIte, matrixMutationWord_cons]
      rw [submatrix_val_matrixMutation_refl C.supp B ⟨k, hk⟩]
    · simp only [hk, ↓reduceDIte]
      rw [submatrix_matrixMutation_component_of_notMem h C hk]

private theorem filterWord_flatMap_val_of_notMem
    (wC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, List C.supp)
    (l : List (diagramGraph B.cartanCompanion).ConnectedComponent)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (hCl : C ∉ l) :
    filterWord C.supp (l.flatMap fun D ↦ (wC D).map Subtype.val) = [] := by
  induction l with
  | nil => simp
  | cons D l ih =>
    rw [List.mem_cons, not_or] at hCl
    rw [List.flatMap_cons, filterWord_append, filterWord_map_val_of_disjoint
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ hCl.1), ih hCl.2, List.nil_append]

private theorem filterWord_flatMap_val
    (wC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, List C.supp)
    (l : List (diagramGraph B.cartanCompanion).ConnectedComponent) (hl : l.Nodup)
    (C : (diagramGraph B.cartanCompanion).ConnectedComponent) (hCl : C ∈ l) :
    filterWord C.supp (l.flatMap fun D ↦ (wC D).map Subtype.val) = wC C := by
  induction l with
  | nil => contradiction
  | cons D l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, filterWord_append]
    rcases List.mem_cons.mp hCl with rfl | hmem
    · rw [filterWord_map_val, filterWord_flatMap_val_of_notMem wC l C hl.1, List.append_nil]
    · have hne : C ≠ D := fun h ↦ hl.1 (h ▸ hmem)
      rw [filterWord_map_val_of_disjoint
        (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ hne), List.nil_append]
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
    filterWord_flatMap_val wC Finset.univ.toList Finset.univ.nodup_toList C
      (Finset.mem_toList.mpr (Finset.mem_univ C))]

end ComponentWords

section FiniteTypeComponents

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

/-- Partitioning `K` into connected components puts the symmetrization `d i * B.cartanCompanion i j`
built from per-component weights `dC` into block-diagonal form, with the per-component
symmetrizations as blocks. -/
private theorem submatrix_componentSymmetrization_eq_blockDiagonal'
    [DecidableEq (diagramGraph B.cartanCompanion).ConnectedComponent]
    (h : B.IsSkewSymmetrizer s)
    (dC : ∀ C : (diagramGraph B.cartanCompanion).ConnectedComponent, C.supp → ℚ) :
    (Matrix.of fun i j : K ↦
        dC ((diagramGraph B.cartanCompanion).connectedComponentMk i) ⟨i, rfl⟩ *
          (B.cartanCompanion i j : ℚ)).submatrix
        (diagramGraph B.cartanCompanion).verticesEquivSigmaConnectedComponent.symm
        (diagramGraph B.cartanCompanion).verticesEquivSigmaConnectedComponent.symm =
      Matrix.blockDiagonal' fun C : (diagramGraph B.cartanCompanion).ConnectedComponent ↦
        Matrix.of fun i j : C.supp ↦ dC C i *
          ((B.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion
            i j : ℚ) := by
  ext ⟨C₁, x₁, hx₁⟩ ⟨C₂, x₂, hx₂⟩
  replace hx₁ : (diagramGraph B.cartanCompanion).connectedComponentMk x₁ = C₁ := hx₁
  replace hx₂ : (diagramGraph B.cartanCompanion).connectedComponentMk x₂ = C₂ := hx₂
  -- `verticesEquivSigmaConnectedComponent.symm` sends `⟨C, ⟨x, hx⟩⟩` to `x` by definition.
  change dC ((diagramGraph B.cartanCompanion).connectedComponentMk x₁) ⟨x₁, rfl⟩ *
    (B.cartanCompanion x₁ x₂ : ℚ) = _
  rw [blockDiagonal'_apply']
  split_ifs with hC
  · subst hC hx₁
    simp [cartanCompanion_submatrix _ Subtype.val_injective]
  · have hne : (diagramGraph B.cartanCompanion).connectedComponentMk x₁ ≠
        (diagramGraph B.cartanCompanion).connectedComponentMk x₂ :=
      fun hmk ↦ hC (hx₁.symm.trans (hmk.trans hx₂))
    have hij : x₁ ≠ x₂ := fun h' ↦ hne (congrArg _ h')
    simp [cartanCompanion_apply_of_ne _ hij, h.apply_eq_zero_of_connectedComponentMk_ne hne]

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
  · choose dC hdC_pos hpdC using fun C ↦ (hftC C).exists_symmetrizer
    let G := diagramGraph B.cartanCompanion
    let d : K → ℚ := fun i ↦ dC (G.connectedComponentMk i) ⟨i, rfl⟩
    refine isFiniteType_of B.cartanCompanion_apply_self
      (fun _ _ hij ↦ B.cartanCompanion_nonpos_of_ne hij) (d := d)
      (fun i ↦ hdC_pos (G.connectedComponentMk i) ⟨i, rfl⟩) ?_
    rw [← posDef_submatrix_equiv G.verticesEquivSigmaConnectedComponent.symm,
      submatrix_componentSymmetrization_eq_blockDiagonal' h dC]
    exact posDef_blockDiagonal'_iff.mpr hpdC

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
    refine ⟨‹Finite K›, fun C ↦ ⟨filterWord C.supp w, ?_⟩⟩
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
      rw [← h.supp_connectedComponentEquivMatrixMutationWord w C, Equiv.apply_symm_apply]
    let e : C'.supp ≃ C.supp := Set.equivOfEq hsupp
    have hsub :
        ((matrixMutationWord (Function.Embedding.refl K) B w).submatrix
            (fun x : C'.supp ↦ x.val) (fun x : C'.supp ↦ x.val)).cartanCompanion =
          ((matrixMutationWord (Function.Embedding.refl K) B w).submatrix
            (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val)).cartanCompanion.submatrix e e := by
      rw [Matrix.submatrix_val_eq_submatrix_equivOfEq _ hsupp hsupp,
        cartanCompanion_submatrix _ e.injective]
    rw [hsub, hw C]
    exact (hwC_ft C).submatrix e.injective

end FiniteTypeComponents

end Matrix.IsSkewSymmetrizer

namespace TauCeti.ExchangeMatrix

variable {K : Type*} [DecidableEq K]

/-- Block-diagonal decomposition of a square `ExchangeMatrix` along connected components of
`diagramGraph B.matrix.cartanCompanion`. -/
theorem submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'
    (B : ExchangeMatrix (Function.Embedding.refl K))
    [DecidableEq (diagramGraph B.matrix.cartanCompanion).ConnectedComponent] :
    B.matrix.submatrix
        (diagramGraph B.matrix.cartanCompanion).verticesEquivSigmaConnectedComponent.symm
        (diagramGraph B.matrix.cartanCompanion).verticesEquivSigmaConnectedComponent.symm =
      Matrix.blockDiagonal' fun C : (diagramGraph B.matrix.cartanCompanion).ConnectedComponent ↦
        B.matrix.submatrix (fun x : C.supp ↦ x.val) (fun x : C.supp ↦ x.val) :=
  B.isSkewSymmetrizer_matrix.submatrix_verticesEquivSigmaConnectedComponent_eq_blockDiagonal'

end TauCeti.ExchangeMatrix
