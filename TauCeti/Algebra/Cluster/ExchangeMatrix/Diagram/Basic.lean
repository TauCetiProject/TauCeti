/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Bipartite
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted exchange diagrams and diagram mutation

Following Fomin and Zelevinsky, a real skew-symmetric matrix `Γ.entry` represents a weighted
directed graph whose directed edges `i → j` correspond to positive entries `0 < Γ.entry i j` with
nonnegative edge weight `(Γ.entry i j) ^ 2`. Mutation of a diagram is matrix mutation on
`Γ.entry` over `ℝ`. When `B` is an integer skew-symmetrizable exchange matrix, assigning entry
`Real.sqrt (s i / s j) * B i j` defines the exchange diagram `h.diagram` of `B`, whose edge
weights equal `|B i j * B j i|`, whose underlying simple graph is `diagramGraph B.cartanCompanion`,
and whose diagram mutation satisfies `(h.matrixMutation k).diagram = h.diagram.mutation k`.

## Main definitions

* `TauCeti.ExchangeDiagram`: weighted exchange diagram given by a real skew-symmetric matrix.
* `TauCeti.ExchangeDiagram.edge`, `TauCeti.ExchangeDiagram.weight`,
  `TauCeti.ExchangeDiagram.graph`: directed edges, weights, and underlying simple graph.
* `TauCeti.ExchangeDiagram.subdiagram`: pullback along a vertex map.
* `TauCeti.ExchangeDiagram.IsSource`, `TauCeti.ExchangeDiagram.IsSink`: source and sink vertices.
* `TauCeti.ExchangeDiagram.mutation`, `TauCeti.ExchangeDiagram.mutationWord`: one-step and
  iterated diagram mutation.
* `TauCeti.ExchangeDiagram.IsTwoFinite`: all mutated edge weights are at most `3`.
* `Matrix.IsSkewSymmetrizer.diagram`: the weighted exchange diagram of a skew-symmetrizable
  integer matrix.

## Main results

* `Matrix.IsSkewSymmetrizer.diagram_matrixMutation`: `Γ(μ_k B) = μ_k Γ(B)`.
* `TauCeti.ExchangeDiagram.IsTwoFinite.not_nonoriented_triangle`: a 2-finite diagram with edge
  weights at least `1` contains no non-oriented triangle.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §§7 and 9.
-/

public section

open Matrix

namespace TauCeti

/-! ### Weighted exchange diagrams -/

/-- A weighted exchange diagram on `K`, encoded by a skew-symmetric real matrix `entry` where
`0 < entry i j` represents a directed edge `i → j` of weight `(entry i j) ^ 2`. -/
@[ext]
structure ExchangeDiagram (K : Type*) where
  /-- The underlying real skew-symmetric weight matrix. -/
  entry : Matrix K K ℝ
  /-- Skew-symmetry of the diagram matrix. -/
  skew : ∀ i j, entry j i = -entry i j

namespace ExchangeDiagram

variable {K L M : Type*}

@[simp]
theorem entry_self (Γ : ExchangeDiagram K) (i : K) : Γ.entry i i = 0 := by
  linarith [Γ.skew i i]

theorem entry_eq_zero_iff (Γ : ExchangeDiagram K) (i j : K) :
    Γ.entry i j = 0 ↔ Γ.entry j i = 0 := by
  rw [Γ.skew i j, neg_eq_zero]

theorem entry_pos_iff (Γ : ExchangeDiagram K) (i j : K) :
    0 < Γ.entry i j ↔ Γ.entry j i < 0 := by
  rw [Γ.skew i j, neg_lt_zero]

theorem entry_neg_iff (Γ : ExchangeDiagram K) (i j : K) :
    Γ.entry i j < 0 ↔ 0 < Γ.entry j i :=
  (Γ.entry_pos_iff j i).symm

/-- Directed edge `i → j` in the exchange diagram `Γ`. -/
def edge (Γ : ExchangeDiagram K) (i j : K) : Prop :=
  0 < Γ.entry i j

theorem edge_def (Γ : ExchangeDiagram K) (i j : K) : Γ.edge i j ↔ 0 < Γ.entry i j := by
  rw [edge]

theorem edge_irrefl (Γ : ExchangeDiagram K) (i : K) : ¬Γ.edge i i := by
  simp [edge_def]

theorem edge_asymm (Γ : ExchangeDiagram K) {i j : K} (h : Γ.edge i j) : ¬Γ.edge j i := by
  rw [edge_def] at h ⊢
  linarith [Γ.skew i j]

theorem entry_neg_of_edge (Γ : ExchangeDiagram K) {i j : K} (h : Γ.edge j i) :
    Γ.entry i j < 0 :=
  (Γ.entry_neg_iff i j).mpr h

/-- The nonnegative weight `(Γ.entry i j) ^ 2` of the edge between `i` and `j`. -/
def weight (Γ : ExchangeDiagram K) (i j : K) : ℝ :=
  (Γ.entry i j) ^ 2

theorem weight_def (Γ : ExchangeDiagram K) (i j : K) : Γ.weight i j = (Γ.entry i j) ^ 2 := by
  rw [weight]

theorem weight_nonneg (Γ : ExchangeDiagram K) (i j : K) : 0 ≤ Γ.weight i j := by
  rw [weight_def]
  exact sq_nonneg _

@[simp]
theorem weight_self (Γ : ExchangeDiagram K) (i : K) : Γ.weight i i = 0 := by
  simp [weight_def]

theorem weight_symm (Γ : ExchangeDiagram K) (i j : K) : Γ.weight j i = Γ.weight i j := by
  simp [weight_def, Γ.skew i j]

@[simp]
theorem weight_eq_zero_iff (Γ : ExchangeDiagram K) (i j : K) :
    Γ.weight i j = 0 ↔ Γ.entry i j = 0 := by
  simp [weight_def]

theorem weight_pos_iff (Γ : ExchangeDiagram K) (i j : K) :
    0 < Γ.weight i j ↔ Γ.entry i j ≠ 0 := by
  simp [weight_def, sq_pos_iff]

theorem entry_eq_sqrt_weight_of_edge (Γ : ExchangeDiagram K) {i j : K} (h : Γ.edge i j) :
    Γ.entry i j = Real.sqrt (Γ.weight i j) := by
  rw [weight_def, Real.sqrt_sq ((Γ.edge_def i j).mp h).le]

theorem entry_eq_neg_sqrt_weight_of_edge (Γ : ExchangeDiagram K) {i j : K} (h : Γ.edge j i) :
    Γ.entry i j = -Real.sqrt (Γ.weight i j) := by
  rw [weight_def, Γ.skew j i, neg_sq, Real.sqrt_sq ((Γ.edge_def j i).mp h).le]

theorem entry_eq_or_neg_of_weight_eq {Γ₁ Γ₂ : ExchangeDiagram K} {i j : K}
    (hw : Γ₁.weight i j = Γ₂.weight i j) :
    Γ₁.entry i j = Γ₂.entry i j ∨ Γ₁.entry i j = -Γ₂.entry i j := by
  rw [weight_def, weight_def] at hw
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hw

/-- The underlying undirected simple graph of an exchange diagram. -/
def graph (Γ : ExchangeDiagram K) : SimpleGraph K where
  Adj i j := Γ.entry i j ≠ 0
  symm := ⟨fun _ _ h ↦ (Γ.entry_eq_zero_iff _ _).not.mp h⟩
  loopless := ⟨fun i h ↦ h (Γ.entry_self i)⟩

@[simp]
theorem graph_adj (Γ : ExchangeDiagram K) (i j : K) : Γ.graph.Adj i j ↔ Γ.entry i j ≠ 0 := by
  rw [graph]

theorem graph_adj_iff_edge_or_edge (Γ : ExchangeDiagram K) (i j : K) :
    Γ.graph.Adj i j ↔ Γ.edge i j ∨ Γ.edge j i := by
  rw [graph_adj, edge_def, edge_def]
  constructor
  · intro h
    rcases lt_trichotomy (Γ.entry i j) 0 with hneg | hz | hpos
    · exact Or.inr ((Γ.entry_neg_iff i j).mp hneg)
    · exact False.elim (h hz)
    · exact Or.inl hpos
  · rintro (h | h)
    · exact h.ne'
    · exact ((Γ.entry_neg_iff i j).mpr h).ne

theorem graph_adj_iff_weight_pos (Γ : ExchangeDiagram K) (i j : K) :
    Γ.graph.Adj i j ↔ 0 < Γ.weight i j := by
  rw [graph_adj, Γ.weight_pos_iff i j]

/-- Reversing all directed edges of a diagram negates its skew-symmetric matrix. -/
instance instNeg : Neg (ExchangeDiagram K) where
  neg Γ :=
    { entry := -Γ.entry
      skew := fun i j ↦ by simp [Γ.skew i j] }

@[simp]
theorem neg_entry (Γ : ExchangeDiagram K) (i j : K) : (-Γ).entry i j = -Γ.entry i j := by
  rw [Neg.neg, instNeg]
  rfl

@[simp]
theorem neg_neg (Γ : ExchangeDiagram K) : -(-Γ) = Γ := by
  ext i j
  simp

@[simp]
theorem neg_edge (Γ : ExchangeDiagram K) (i j : K) : (-Γ).edge i j ↔ Γ.edge j i := by
  simp [edge_def, Γ.skew i j]

@[simp]
theorem neg_weight (Γ : ExchangeDiagram K) (i j : K) : (-Γ).weight i j = Γ.weight i j := by
  simp [weight_def]

@[simp]
theorem neg_graph (Γ : ExchangeDiagram K) : (-Γ).graph = Γ.graph := by
  ext i j
  simp

/-- Pull back a diagram along a map of vertex types. -/
def subdiagram (Γ : ExchangeDiagram K) (f : L → K) : ExchangeDiagram L where
  entry := Γ.entry.submatrix f f
  skew := fun i j ↦ Γ.skew (f i) (f j)

@[simp]
theorem subdiagram_entry (Γ : ExchangeDiagram K) (f : L → K) (i j : L) :
    (Γ.subdiagram f).entry i j = Γ.entry (f i) (f j) := by
  rw [subdiagram]
  rfl

@[simp]
theorem subdiagram_edge (Γ : ExchangeDiagram K) (f : L → K) (i j : L) :
    (Γ.subdiagram f).edge i j ↔ Γ.edge (f i) (f j) := by
  simp [edge_def]

@[simp]
theorem subdiagram_weight (Γ : ExchangeDiagram K) (f : L → K) (i j : L) :
    (Γ.subdiagram f).weight i j = Γ.weight (f i) (f j) := by
  simp [weight_def]

@[simp]
theorem subdiagram_graph (Γ : ExchangeDiagram K) (f : L → K) :
    (Γ.subdiagram f).graph = Γ.graph.comap f := by
  ext i j
  simp

@[simp]
theorem subdiagram_neg (Γ : ExchangeDiagram K) (f : L → K) :
    (-Γ).subdiagram f = -(Γ.subdiagram f) := by
  ext i j
  simp

theorem subdiagram_comp (Γ : ExchangeDiagram K) (f : L → K) (g : M → L) :
    (Γ.subdiagram f).subdiagram g = Γ.subdiagram (f ∘ g) := by
  ext i j
  simp

@[simp]
theorem subdiagram_id (Γ : ExchangeDiagram K) : Γ.subdiagram id = Γ := by
  ext i j
  simp

/-- A vertex `k` is a source if every incident entry from `k` is nonnegative (no incoming
edges). -/
def IsSource (Γ : ExchangeDiagram K) (k : K) : Prop :=
  ∀ j, 0 ≤ Γ.entry k j

/-- A vertex `k` is a sink if every incident entry from `k` is nonpositive (no outgoing
edges). -/
def IsSink (Γ : ExchangeDiagram K) (k : K) : Prop :=
  ∀ j, Γ.entry k j ≤ 0

theorem isSource_def (Γ : ExchangeDiagram K) (k : K) :
    Γ.IsSource k ↔ ∀ j, 0 ≤ Γ.entry k j := by
  rw [IsSource]

theorem isSink_def (Γ : ExchangeDiagram K) (k : K) :
    Γ.IsSink k ↔ ∀ j, Γ.entry k j ≤ 0 := by
  rw [IsSink]

theorem isSource_iff_forall_not_edge (Γ : ExchangeDiagram K) (k : K) :
    Γ.IsSource k ↔ ∀ j, ¬Γ.edge j k := by
  rw [isSource_def]
  refine forall_congr' fun j ↦ ?_
  rw [edge_def, Γ.skew k j, neg_pos, not_lt]

theorem isSink_iff_forall_not_edge (Γ : ExchangeDiagram K) (k : K) :
    Γ.IsSink k ↔ ∀ j, ¬Γ.edge k j := by
  rw [isSink_def]
  simp only [edge_def, not_lt]

@[simp]
theorem isSource_neg_iff (Γ : ExchangeDiagram K) (k : K) : (-Γ).IsSource k ↔ Γ.IsSink k := by
  simp [isSource_def, isSink_def]

@[simp]
theorem isSink_neg_iff (Γ : ExchangeDiagram K) (k : K) : (-Γ).IsSink k ↔ Γ.IsSource k := by
  simp [isSource_def, isSink_def]

/-- Any vertex of degree at most `1` in the underlying graph is a source or a sink. -/
theorem isSource_or_isSink_of_degree_le_one [Fintype K] {Γ : ExchangeDiagram K}
    [DecidableRel Γ.graph.Adj] {v : K} (hdeg : Γ.graph.degree v ≤ 1) :
    Γ.IsSource v ∨ Γ.IsSink v := by
  classical
  by_contra! h
  obtain ⟨hsrc, hsnk⟩ := h
  simp only [isSource_def, isSink_def, not_forall, not_le] at hsrc hsnk
  obtain ⟨a, ha⟩ := hsrc
  obtain ⟨b, hb⟩ := hsnk
  have hav : a ∈ Γ.graph.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, Γ.graph_adj]
    exact ne_of_lt ha
  have hbv : b ∈ Γ.graph.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, Γ.graph_adj]
    exact ne_of_gt hb
  have hab : a ≠ b := fun heq ↦ by linarith [heq ▸ ha]
  have hcard : 2 ≤ (Γ.graph.neighborFinset v).card :=
    Finset.one_lt_card.mpr ⟨a, hav, b, hbv, hab⟩
  rw [← Γ.graph.card_neighborFinset_eq_degree] at hdeg
  omega

/-! ### Diagram mutation -/

section Mutation

variable [DecidableEq K]

private theorem skew_matrixMutation (Γ : ExchangeDiagram K) (k : K) (i j : K) :
    matrixMutation (Function.Embedding.refl K) Γ.entry k j i =
      -matrixMutation (Function.Embedding.refl K) Γ.entry k i j := by
  by_cases hi : i = k
  · subst hi
    simp only [matrixMutation_apply, Function.Embedding.refl_apply, or_true, true_or, ite_true,
      Γ.skew i j]
  · by_cases hj : j = k
    · subst hj
      simp only [matrixMutation_apply, Function.Embedding.refl_apply, or_true, true_or, ite_true,
        Γ.skew i j]
    · rw [matrixMutation_apply_of_ne hj hi, matrixMutation_apply_of_ne hi hj]
      simp only [Function.Embedding.refl_apply]
      have h1 : Γ.entry j k = -Γ.entry k j := Γ.skew k j
      have h2 : Γ.entry k i = -Γ.entry i k := Γ.skew i k
      rw [Γ.skew i j, h1, h2, posPart_neg, negPart_neg, posPart_neg, negPart_neg]
      ring

/-- Mutate an exchange diagram in direction `k` by applying matrix mutation to `Γ.entry`. -/
noncomputable def mutation (Γ : ExchangeDiagram K) (k : K) : ExchangeDiagram K where
  entry := matrixMutation (Function.Embedding.refl K) Γ.entry k
  skew := Γ.skew_matrixMutation k

theorem mutation_entry (Γ : ExchangeDiagram K) (k i j : K) :
    (Γ.mutation k).entry i j = matrixMutation (Function.Embedding.refl K) Γ.entry k i j := by
  rw [mutation]

@[simp]
theorem mutation_entry_self_left (Γ : ExchangeDiagram K) (k j : K) :
    (Γ.mutation k).entry k j = -Γ.entry k j := by
  rw [mutation_entry]
  exact matrixMutation_apply_row (row := Function.Embedding.refl K) (B := Γ.entry) (k := k) j

@[simp]
theorem mutation_entry_self_right (Γ : ExchangeDiagram K) (k i : K) :
    (Γ.mutation k).entry i k = -Γ.entry i k := by
  rw [mutation_entry]
  exact matrixMutation_apply_col (row := Function.Embedding.refl K) (B := Γ.entry) (k := k) i

theorem mutation_entry_of_ne (Γ : ExchangeDiagram K) {k i j : K} (hi : i ≠ k) (hj : j ≠ k) :
    (Γ.mutation k).entry i j =
      Γ.entry i j + (Γ.entry i k)⁺ * (Γ.entry k j)⁺ - (Γ.entry i k)⁻ * (Γ.entry k j)⁻ := by
  rw [mutation_entry, matrixMutation_apply_of_ne hi hj]
  rfl

theorem mutation_entry_of_edge_edge (Γ : ExchangeDiagram K) {i k j : K}
    (hik : Γ.edge i k) (hkj : Γ.edge k j) :
    (Γ.mutation k).entry i j = Γ.entry i j + Γ.entry i k * Γ.entry k j := by
  have hi : i ≠ k := fun h ↦ Γ.edge_irrefl k (h ▸ hik)
  have hj : j ≠ k := fun h ↦ Γ.edge_irrefl k (h ▸ hkj)
  rw [Γ.mutation_entry_of_ne hi hj]
  rw [edge_def] at hik hkj
  rw [posPart_eq_self.mpr hik.le, posPart_eq_self.mpr hkj.le,
    negPart_eq_zero.mpr hik.le, zero_mul, sub_zero]

theorem mutation_entry_of_not_directed_path (Γ : ExchangeDiagram K) {k i j : K}
    (hi : i ≠ k) (hj : j ≠ k)
    (h1 : Γ.entry i k ≤ 0 ∨ Γ.entry k j ≤ 0) (h2 : 0 ≤ Γ.entry i k ∨ 0 ≤ Γ.entry k j) :
    (Γ.mutation k).entry i j = Γ.entry i j := by
  rw [Γ.mutation_entry_of_ne hi hj]
  have hp : (Γ.entry i k)⁺ * (Γ.entry k j)⁺ = 0 := by
    rcases h1 with h | h <;> simp [posPart_eq_zero.mpr h]
  have hn : (Γ.entry i k)⁻ * (Γ.entry k j)⁻ = 0 := by
    rcases h2 with h | h <;> simp [negPart_eq_zero.mpr h]
  rw [hp, hn, add_zero, sub_zero]

theorem mutation_entry_of_eq_zero (Γ : ExchangeDiagram K) {k i j : K}
    (hi : i ≠ k) (hj : j ≠ k) (h : Γ.entry i k = 0 ∨ Γ.entry k j = 0) :
    (Γ.mutation k).entry i j = Γ.entry i j := by
  rcases h with h | h
  · exact Γ.mutation_entry_of_not_directed_path hi hj (Or.inl h.le) (Or.inl h.ge)
  · exact Γ.mutation_entry_of_not_directed_path hi hj (Or.inr h.le) (Or.inr h.ge)

@[simp]
theorem mutation_mutation (Γ : ExchangeDiagram K) (k : K) :
    (Γ.mutation k).mutation k = Γ := by
  ext i j
  simp only [mutation_entry]
  exact congrFun (congrFun
    (matrixMutation_matrixMutation (Function.Embedding.refl K) Γ.entry k) i) j

theorem mutation_involutive (k : K) :
    Function.Involutive (fun Γ : ExchangeDiagram K ↦ Γ.mutation k) :=
  fun Γ ↦ Γ.mutation_mutation k

@[simp]
theorem mutation_neg (Γ : ExchangeDiagram K) (k : K) : (-Γ).mutation k = -Γ.mutation k := by
  ext i j
  rw [mutation_entry, neg_entry, mutation_entry]
  exact congrFun (congrFun (matrixMutation_neg (Function.Embedding.refl K) Γ.entry k) i) j

theorem mutation_subdiagram [DecidableEq L] (Γ : ExchangeDiagram K) {f : L → K}
    (hf : Function.Injective f) (k : L) :
    (Γ.subdiagram f).mutation k = (Γ.mutation (f k)).subdiagram f := by
  ext i j
  rw [mutation_entry, subdiagram_entry, mutation_entry]
  exact congrFun (congrFun (matrixMutation_submatrix hf (fun _ ↦ rfl) Γ.entry k) i) j

theorem mutation_entry_of_isSource_or_isSink (Γ : ExchangeDiagram K) {k : K}
    (hk : Γ.IsSource k ∨ Γ.IsSink k) (i j : K) :
    (Γ.mutation k).entry i j = if i = k ∨ j = k then -Γ.entry i j else Γ.entry i j := by
  split_ifs with hik
  · rcases hik with rfl | rfl <;> simp
  · push Not at hik
    rcases hk with hsrc | hsnk
    · refine Γ.mutation_entry_of_not_directed_path hik.1 hik.2 (Or.inl ?_)
        (Or.inr ((Γ.isSource_def k).mp hsrc j))
      rw [Γ.skew k i]; exact neg_nonpos.mpr ((Γ.isSource_def k).mp hsrc i)
    · refine Γ.mutation_entry_of_not_directed_path hik.1 hik.2
        (Or.inr ((Γ.isSink_def k).mp hsnk j)) (Or.inl ?_)
      rw [Γ.skew k i]; exact neg_nonneg.mpr ((Γ.isSink_def k).mp hsnk i)

theorem mutation_weight_of_isSource_or_isSink (Γ : ExchangeDiagram K) {k : K}
    (hk : Γ.IsSource k ∨ Γ.IsSink k) (i j : K) :
    (Γ.mutation k).weight i j = Γ.weight i j := by
  rw [weight_def, weight_def, Γ.mutation_entry_of_isSource_or_isSink hk]
  split_ifs <;> simp

theorem mutation_graph_of_isSource_or_isSink (Γ : ExchangeDiagram K) {k : K}
    (hk : Γ.IsSource k ∨ Γ.IsSink k) :
    (Γ.mutation k).graph = Γ.graph := by
  ext i j
  simp only [graph_adj_iff_weight_pos, Γ.mutation_weight_of_isSource_or_isSink hk]

theorem subdiagram_mutation_of_notMem_range (Γ : ExchangeDiagram K) {f : L → K} {k : K}
    (hk : Γ.IsSource k ∨ Γ.IsSink k) (hn : k ∉ Set.range f) :
    (Γ.mutation k).subdiagram f = Γ.subdiagram f := by
  ext i j
  have hi : f i ≠ k := fun h ↦ hn ⟨i, h⟩
  have hj : f j ≠ k := fun h ↦ hn ⟨j, h⟩
  simp [subdiagram_entry, Γ.mutation_entry_of_isSource_or_isSink hk, hi, hj]

/-- Iterated mutation of an exchange diagram along a finite word in reading order. -/
noncomputable def mutationWord (Γ : ExchangeDiagram K) (w : List K) : ExchangeDiagram K :=
  w.foldl mutation Γ

@[simp]
theorem mutationWord_nil (Γ : ExchangeDiagram K) : Γ.mutationWord [] = Γ := by
  rw [mutationWord]; rfl

@[simp]
theorem mutationWord_cons (Γ : ExchangeDiagram K) (k : K) (w : List K) :
    Γ.mutationWord (k :: w) = (Γ.mutation k).mutationWord w := by
  rw [mutationWord, mutationWord]; rfl

@[simp]
theorem mutationWord_append (Γ : ExchangeDiagram K) (u v : List K) :
    Γ.mutationWord (u ++ v) = (Γ.mutationWord u).mutationWord v := by
  rw [mutationWord, mutationWord, mutationWord, List.foldl_append]

@[simp]
theorem mutationWord_mutationWord_reverse (Γ : ExchangeDiagram K) (w : List K) :
    (Γ.mutationWord w).mutationWord w.reverse = Γ := by
  rw [mutationWord, mutationWord]
  exact foldl_reverse_foldl_of_involutive _ (fun k D ↦ D.mutation_mutation k) w Γ

@[simp]
theorem mutationWord_reverse_mutationWord (Γ : ExchangeDiagram K) (w : List K) :
    (Γ.mutationWord w.reverse).mutationWord w = Γ := by
  rw [mutationWord, mutationWord]
  exact foldl_foldl_reverse_of_involutive _ (fun k D ↦ D.mutation_mutation k) w Γ

@[simp]
theorem mutationWord_neg (Γ : ExchangeDiagram K) (w : List K) :
    (-Γ).mutationWord w = -Γ.mutationWord w := by
  rw [mutationWord, mutationWord]
  exact List.foldl_hom Neg.neg (fun D k ↦ D.mutation_neg k)

theorem mutationWord_subdiagram [DecidableEq L] (Γ : ExchangeDiagram K) {f : L → K}
    (hf : Function.Injective f) (w : List L) :
    (Γ.subdiagram f).mutationWord w = (Γ.mutationWord (w.map f)).subdiagram f := by
  rw [mutationWord, mutationWord, List.foldl_map]
  exact List.foldl_hom (fun D : ExchangeDiagram K ↦ D.subdiagram f)
    (fun D k ↦ D.mutation_subdiagram hf k)

/-- A word `w` is an admissible source/sink mutation sequence for `Γ` if each letter mutates a
vertex that is currently a source or a sink. -/
def IsSourceOrSinkWord (Γ : ExchangeDiagram K) : List K → Prop
  | [] => True
  | k :: w => (Γ.IsSource k ∨ Γ.IsSink k) ∧ (Γ.mutation k).IsSourceOrSinkWord w

@[simp]
theorem isSourceOrSinkWord_nil (Γ : ExchangeDiagram K) : Γ.IsSourceOrSinkWord [] := by
  rw [IsSourceOrSinkWord]; trivial

@[simp]
theorem isSourceOrSinkWord_cons (Γ : ExchangeDiagram K) (k : K) (w : List K) :
    Γ.IsSourceOrSinkWord (k :: w) ↔
      (Γ.IsSource k ∨ Γ.IsSink k) ∧ (Γ.mutation k).IsSourceOrSinkWord w := by
  rw [IsSourceOrSinkWord]

@[simp]
theorem isSourceOrSinkWord_append (Γ : ExchangeDiagram K) (u v : List K) :
    Γ.IsSourceOrSinkWord (u ++ v) ↔
      Γ.IsSourceOrSinkWord u ∧ (Γ.mutationWord u).IsSourceOrSinkWord v := by
  induction u generalizing Γ with
  | nil => simp
  | cons k u ih =>
    simp only [List.cons_append, isSourceOrSinkWord_cons, mutationWord_cons, ih, and_assoc]

theorem mutationWord_weight_of_isSourceOrSinkWord {Γ : ExchangeDiagram K} {w : List K}
    (hw : Γ.IsSourceOrSinkWord w) (i j : K) :
    (Γ.mutationWord w).weight i j = Γ.weight i j := by
  induction w generalizing Γ with
  | nil => simp
  | cons k w ih =>
    rw [isSourceOrSinkWord_cons] at hw
    rw [mutationWord_cons, ih hw.2, Γ.mutation_weight_of_isSource_or_isSink hw.1]

theorem mutationWord_graph_of_isSourceOrSinkWord {Γ : ExchangeDiagram K} {w : List K}
    (hw : Γ.IsSourceOrSinkWord w) :
    (Γ.mutationWord w).graph = Γ.graph := by
  ext i j
  simp only [graph_adj_iff_weight_pos, Γ.mutationWord_weight_of_isSourceOrSinkWord hw]

end Mutation

section TwoFinite

variable {K L : Type*} [DecidableEq K]

/-- An exchange diagram is 2-finite if every mutated diagram has all edge weights at most `3`. -/
def IsTwoFinite (Γ : ExchangeDiagram K) : Prop :=
  ∀ w : List K, ∀ i j : K, (Γ.mutationWord w).weight i j ≤ 3

theorem IsTwoFinite.weight_le_three {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) (i j : K) :
    Γ.weight i j ≤ 3 := by
  simpa using hΓ [] i j

theorem IsTwoFinite.mutation {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) (k : K) :
    (Γ.mutation k).IsTwoFinite := by
  intro w i j
  simpa only [mutationWord_cons] using hΓ (k :: w) i j

theorem IsTwoFinite.mutationWord {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) (w : List K) :
    (Γ.mutationWord w).IsTwoFinite := by
  intro w' i j
  simpa only [mutationWord_append] using hΓ (w ++ w') i j

theorem IsTwoFinite.subdiagram [DecidableEq L] {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite)
    {f : L → K} (hf : Function.Injective f) : (Γ.subdiagram f).IsTwoFinite := by
  intro w i j
  rw [mutationWord_subdiagram Γ hf w, subdiagram_weight]
  exact hΓ (w.map f) (f i) (f j)

theorem IsTwoFinite.neg {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite) : (-Γ).IsTwoFinite := by
  intro w i j
  rw [mutationWord_neg, neg_weight]
  exact hΓ w i j

/-- A 2-finite diagram with weights at least `1` cannot contain a non-oriented triangle
`a → b → c` with `a → c`. -/
theorem IsTwoFinite.not_nonoriented_triangle {Γ : ExchangeDiagram K} (hΓ : Γ.IsTwoFinite)
    {a b c : K} (hab : Γ.edge a b) (hbc : Γ.edge b c) (hac : Γ.edge a c)
    (wab : 1 ≤ Γ.weight a b) (wbc : 1 ≤ Γ.weight b c) (wac : 1 ≤ Γ.weight a c) : False := by
  rw [weight_def] at wab wbc wac
  rw [edge_def] at hab hbc hac
  have ha : 1 ≤ Γ.entry a b := by nlinarith
  have hb : 1 ≤ Γ.entry b c := by nlinarith
  have hc : 1 ≤ Γ.entry a c := by nlinarith
  have hmut : (Γ.mutation b).entry a c = Γ.entry a c + Γ.entry a b * Γ.entry b c :=
    Γ.mutation_entry_of_edge_edge ((Γ.edge_def a b).mpr hab) ((Γ.edge_def b c).mpr hbc)
  have hge : 2 ≤ (Γ.mutation b).entry a c := by nlinarith
  have hw : 4 ≤ (Γ.mutation b).weight a c := by
    rw [weight_def]
    nlinarith
  linarith [(hΓ.mutation b).weight_le_three a c]

end TwoFinite

end ExchangeDiagram

end TauCeti

namespace Matrix.IsSkewSymmetrizer

open TauCeti

/-! ### Exchange diagram of a skew-symmetrizable integer matrix -/

section Diagram

variable {K L : Type*} {B : Matrix K K ℤ} {s : K → ℤ}

/-- The weighted exchange diagram associated to a skew-symmetrizable integer matrix `B`:
entry `(i, j)` has the sign of `B i j` and magnitude `Real.sqrt |B i j * B j i|`. -/
noncomputable def diagram (_h : B.IsSkewSymmetrizer s) : ExchangeDiagram K where
  entry := Matrix.of fun i j ↦
    if 0 < B i j then Real.sqrt |(B i j * B j i : ℝ)|
    else if B i j < 0 then -Real.sqrt |(B i j * B j i : ℝ)|
    else 0
  skew i j := by
    dsimp only [Matrix.of_apply]
    rcases lt_trichotomy (B i j) 0 with hij | hij | hij
    · have hji : 0 < B j i := (_h.apply_pos_iff (i := j) (j := i)).mpr hij
      simp [hij, hji, hij.not_gt, mul_comm, abs_mul]
    · have hji : B j i = 0 := (_h.apply_eq_zero_iff).mp hij
      simp [hij, hji]
    · have hji : B j i < 0 := (_h.apply_pos_iff (i := i) (j := j)).mp hij
      simp [hij, hji, hji.not_gt, mul_comm, abs_mul]

private theorem diagram_entry_apply (h : B.IsSkewSymmetrizer s) (i j : K) :
    h.diagram.entry i j =
      if 0 < B i j then Real.sqrt |(B i j * B j i : ℝ)|
      else if B i j < 0 then -Real.sqrt |(B i j * B j i : ℝ)|
      else 0 := by
  rw [diagram]
  rfl

private theorem abs_mul_eq_div_mul_sq (h : B.IsSkewSymmetrizer s) (i j : K) :
    |(B i j * B j i : ℝ)| = ((s i : ℝ) / (s j : ℝ)) * (B i j : ℝ) ^ 2 := by
  have hsi : (0 : ℝ) < s i := Int.cast_pos.mpr (h.pos i)
  have hsj : (0 : ℝ) < s j := Int.cast_pos.mpr (h.pos j)
  have hskew : (s i : ℝ) * (B i j : ℝ) = -((s j : ℝ) * (B j i : ℝ)) := by
    exact_mod_cast h.mul_apply i j
  have hprod : -(B i j * B j i : ℝ) = ((s i : ℝ) / (s j : ℝ)) * (B i j : ℝ) ^ 2 := by
    field_simp [hsj.ne']
    linear_combination -(B i j : ℝ) * hskew
  have hnonpos : (B i j * B j i : ℝ) ≤ 0 := by
    have hnn : 0 ≤ ((s i : ℝ) / (s j : ℝ)) * (B i j : ℝ) ^ 2 := by positivity
    linarith [hprod]
  rw [abs_of_nonpos hnonpos, hprod]

/-- In terms of any skew-symmetrizer `s`, the diagram matrix is `Real.sqrt (s i / s j) * B i j`. -/
theorem diagram_entry_eq_sqrt_div_mul (h : B.IsSkewSymmetrizer s) (i j : K) :
    h.diagram.entry i j = Real.sqrt ((s i : ℝ) / (s j : ℝ)) * (B i j : ℝ) := by
  rw [h.diagram_entry_apply, h.abs_mul_eq_div_mul_sq i j]
  have hsi : (0 : ℝ) < s i := Int.cast_pos.mpr (h.pos i)
  have hsj : (0 : ℝ) < s j := Int.cast_pos.mpr (h.pos j)
  rcases lt_trichotomy (B i j) 0 with hij | hij | hij
  · have hbr : (B i j : ℝ) < 0 := Int.cast_lt_zero.mpr hij
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij.not_gt h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij)),
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_neg hbr]
    ring
  · simp [hij]
  · have hbr : (0 : ℝ) < B i j := Int.cast_pos.mpr hij
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij)),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hbr.le]

@[simp]
theorem diagram_edge_iff (h : B.IsSkewSymmetrizer s) (i j : K) :
    h.diagram.edge i j ↔ 0 < B i j := by
  have hsi : (0 : ℝ) < s i := Int.cast_pos.mpr (h.pos i)
  have hsj : (0 : ℝ) < s j := Int.cast_pos.mpr (h.pos j)
  rw [ExchangeDiagram.edge_def, h.diagram_entry_eq_sqrt_div_mul,
    mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (by positivity)), Int.cast_pos]

@[simp]
theorem diagram_weight (h : B.IsSkewSymmetrizer s) (i j : K) :
    h.diagram.weight i j = |(B i j * B j i : ℝ)| := by
  rw [ExchangeDiagram.weight_def, h.diagram_entry_apply]
  split_ifs with hp hn
  · rw [Real.sq_sqrt (abs_nonneg _)]
  · rw [neg_sq, Real.sq_sqrt (abs_nonneg _)]
  · have hz : B i j = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
    simp [hz]

theorem diagram_weight_ge_one_of_adj (h : B.IsSkewSymmetrizer s) {i j : K}
    (hadj : h.diagram.graph.Adj i j) : 1 ≤ h.diagram.weight i j := by
  rw [h.diagram_weight]
  rw [ExchangeDiagram.graph_adj, h.diagram_entry_eq_sqrt_div_mul] at hadj
  have hBij : B i j ≠ 0 := fun hb ↦ hadj (by simp [hb])
  have hBji : B j i ≠ 0 := (h.apply_eq_zero_iff.not).mp hBij
  have hne : |B i j * B j i| ≠ 0 := by simp [hBij, hBji]
  have hpos : (1 : ℤ) ≤ |B i j * B j i| := by
    have := abs_nonneg (B i j * B j i)
    omega
  exact_mod_cast hpos

@[simp]
theorem diagram_graph [DecidableEq K] (h : B.IsSkewSymmetrizer s) :
    h.diagram.graph = diagramGraph B.cartanCompanion := by
  ext i j
  rw [ExchangeDiagram.graph_adj, diagramGraph_adj, h.diagram_entry_eq_sqrt_div_mul]
  have hsi : (0 : ℝ) < s i := Int.cast_pos.mpr (h.pos i)
  have hsj : (0 : ℝ) < s j := Int.cast_pos.mpr (h.pos j)
  have hsqrt : Real.sqrt ((s i : ℝ) / (s j : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [ne_eq, mul_eq_zero, or_iff_right hsqrt, Int.cast_eq_zero]
  by_cases hij : i = j
  · subst hij; simp [h.apply_self i]
  · simp only [ne_eq, cartanCompanion_apply_eq_zero_iff, not_and]
    exact ⟨fun h0 ↦ ⟨hij, fun _ ↦ h0, fun _ ↦ h.apply_eq_zero_iff.not.mp h0⟩,
      fun ⟨_, h1, _⟩ ↦ h1 hij⟩

theorem diagram_isSource_iff (h : B.IsSkewSymmetrizer s) (k : K) :
    h.diagram.IsSource k ↔ ∀ j, 0 ≤ B k j := by
  have hsi : (0 : ℝ) < s k := Int.cast_pos.mpr (h.pos k)
  rw [ExchangeDiagram.isSource_def]
  refine forall_congr' fun j ↦ ?_
  have hsj : (0 : ℝ) < s j := Int.cast_pos.mpr (h.pos j)
  have hpos : 0 < Real.sqrt ((s k : ℝ) / (s j : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [h.diagram_entry_eq_sqrt_div_mul]
  constructor
  · intro hm
    by_contra! hlt
    have : Real.sqrt ((s k : ℝ) / (s j : ℝ)) * (B k j : ℝ) < 0 :=
      mul_neg_of_pos_of_neg hpos (Int.cast_lt_zero.mpr hlt)
    linarith
  · intro hb
    exact mul_nonneg hpos.le (by exact_mod_cast hb)

theorem diagram_isSink_iff (h : B.IsSkewSymmetrizer s) (k : K) :
    h.diagram.IsSink k ↔ ∀ j, B k j ≤ 0 := by
  have hsi : (0 : ℝ) < s k := Int.cast_pos.mpr (h.pos k)
  rw [ExchangeDiagram.isSink_def]
  refine forall_congr' fun j ↦ ?_
  have hsj : (0 : ℝ) < s j := Int.cast_pos.mpr (h.pos j)
  have hpos : 0 < Real.sqrt ((s k : ℝ) / (s j : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [h.diagram_entry_eq_sqrt_div_mul]
  constructor
  · intro hm
    by_contra! hgt
    have : 0 < Real.sqrt ((s k : ℝ) / (s j : ℝ)) * (B k j : ℝ) :=
      mul_pos hpos (Int.cast_pos.mpr hgt)
    linarith
  · intro hb
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Int.cast_nonpos.mpr hb)

@[simp]
theorem diagram_neg (h : B.IsSkewSymmetrizer s) : h.neg.diagram = -h.diagram := by
  ext i j
  simp only [ExchangeDiagram.neg_entry, h.neg.diagram_entry_eq_sqrt_div_mul,
    h.diagram_entry_eq_sqrt_div_mul, Matrix.neg_apply, Int.cast_neg]
  ring

@[simp]
theorem diagram_submatrix (h : B.IsSkewSymmetrizer s) (f : L → K) :
    (h.submatrix f).diagram = h.diagram.subdiagram f := by
  ext i j
  simp [diagram_entry_apply]

private theorem posPart_mul_nonneg_real (a b : ℝ) (ha : 0 ≤ a) : (a * b)⁺ = a * b⁺ := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ ha, mul_zero]

private theorem negPart_mul_nonneg_real (a b : ℝ) (ha : 0 ≤ a) : (a * b)⁻ = a * b⁻ := by
  rw [negPart_def, negPart_def, mul_max_of_nonneg _ _ ha, mul_neg, mul_zero]

/-- Diagram construction commutes with matrix mutation: `Γ(μ_k B) = μ_k Γ(B)`. -/
@[simp]
theorem diagram_matrixMutation [DecidableEq K] (h : B.IsSkewSymmetrizer s) (k : K) :
    (h.matrixMutation k).diagram = h.diagram.mutation k := by
  ext i j
  have hsi : (0 : ℝ) < s i := Int.cast_pos.mpr (h.pos i)
  have hsk : (0 : ℝ) < s k := Int.cast_pos.mpr (h.pos k)
  rw [(h.matrixMutation k).diagram_entry_eq_sqrt_div_mul]
  by_cases hi : i = k
  · subst hi; simp [h.diagram_entry_eq_sqrt_div_mul]
  by_cases hj : j = k
  · subst hj; simp [h.diagram_entry_eq_sqrt_div_mul]
  rw [h.diagram.mutation_entry_of_ne hi hj, matrixMutation_apply_of_ne hi hj,
    h.diagram_entry_eq_sqrt_div_mul i j, h.diagram_entry_eq_sqrt_div_mul i k,
    h.diagram_entry_eq_sqrt_div_mul k j]
  have hsqrt : Real.sqrt ((s i : ℝ) / (s k : ℝ)) * Real.sqrt ((s k : ℝ) / (s j : ℝ)) =
      Real.sqrt ((s i : ℝ) / (s j : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hsk.ne']
  rw [posPart_mul_nonneg_real _ _ (Real.sqrt_nonneg _),
    posPart_mul_nonneg_real _ _ (Real.sqrt_nonneg _),
    negPart_mul_nonneg_real _ _ (Real.sqrt_nonneg _),
    negPart_mul_nonneg_real _ _ (Real.sqrt_nonneg _)]
  simp only [posPart_def, negPart_def, Function.Embedding.refl_apply]
  push_cast
  rw [← hsqrt]
  ring

/-- Iterating matrix mutations along a word commutes with passing to the exchange diagram. -/
@[simp]
theorem diagram_matrixMutationWord [DecidableEq K] (h : B.IsSkewSymmetrizer s) (w : List K) :
    (h.matrixMutationWord w).diagram = h.diagram.mutationWord w := by
  induction w generalizing B with
  | nil =>
    ext i j
    simp only [ExchangeDiagram.mutationWord_nil, diagram_entry_apply, matrixMutationWord_nil]
  | cons k w ih =>
    have hcons : (h.matrixMutationWord (k :: w)).diagram =
        ((h.matrixMutation k).matrixMutationWord w).diagram := by
      ext i j
      simp only [diagram_entry_apply, matrixMutationWord_cons]
    rw [hcons, ExchangeDiagram.mutationWord_cons, ← h.diagram_matrixMutation k]
    exact ih (h.matrixMutation k)

/-- A source/sink mutation sequence on `h.diagram` preserves `B.cartanCompanion`. -/
theorem cartanCompanion_matrixMutationWord_of_isSourceOrSinkWord [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) {w : List K} (hw : h.diagram.IsSourceOrSinkWord w) :
    (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion = B.cartanCompanion := by
  induction w generalizing B with
  | nil => rw [matrixMutationWord_nil]
  | cons k w ih =>
    rw [ExchangeDiagram.isSourceOrSinkWord_cons] at hw
    obtain ⟨hk, hw'⟩ := hw
    have hk' : (∀ l, 0 ≤ B k l) ∨ ∀ l, B k l ≤ 0 := by
      simpa only [h.diagram_isSource_iff, h.diagram_isSink_iff] using hk
    have hmut : (matrixMutationWord (Function.Embedding.refl K)
        (matrixMutation (Function.Embedding.refl K) B k) w).cartanCompanion =
        (matrixMutation (Function.Embedding.refl K) B k).cartanCompanion := by
      refine ih (h.matrixMutation k) ?_
      simpa only [h.diagram_matrixMutation] using hw'
    rw [matrixMutationWord_cons, hmut,
      h.cartanCompanion_matrixMutation_of_row_nonneg_or_nonpos k hk']

/-- A skew-symmetrizable integer matrix yields a 2-finite diagram exactly when every matrix in
its mutation class satisfies `|b'ᵢⱼ b'ⱼᵢ| ≤ 3`. -/
theorem isTwoFinite_diagram_iff [DecidableEq K] (h : B.IsSkewSymmetrizer s) :
    h.diagram.IsTwoFinite ↔
      ∀ w : List K, ∀ i j : K, i ≠ j →
        |matrixMutationWord (Function.Embedding.refl K) B w i j *
          matrixMutationWord (Function.Embedding.refl K) B w j i| ≤ 3 := by
  constructor
  · intro h2 w i j _
    have hw := h2 w i j
    rw [← h.diagram_matrixMutationWord w, (h.matrixMutationWord w).diagram_weight] at hw
    exact_mod_cast hw
  · intro hbound w i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [← h.diagram_matrixMutationWord w, (h.matrixMutationWord w).diagram_weight]
      have hb : (|matrixMutationWord (Function.Embedding.refl K) B w i j *
          matrixMutationWord (Function.Embedding.refl K) B w j i| : ℝ) ≤ 3 := by
        exact_mod_cast hbound w i j hij
      simpa using hb

end Diagram

end Matrix.IsSkewSymmetrizer
