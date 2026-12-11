/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Acyclic.DoubleEdge

import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.AffineObstructions
import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Acyclic.Contraction
import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.Basic
import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.FiniteType
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Components
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Classification
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Reindex
import TauCeti.LinearAlgebra.RootSystem.FiniteType.TypeA
import TauCeti.LinearAlgebra.RootSystem.RankTwo
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Acyclic 2-finite exchange diagrams are of finite type

This file proves the acyclic direction of the Fomin--Zelevinsky finite-type classification for
exchange matrices: every finite skew-symmetrizable integer matrix whose exchange diagram is
acyclic and 2-finite has a Cartan companion of finite type (`TauCeti.IsFiniteType`).

Combining this with `Matrix.IsSkewSymmetrizer.isTwoFinite_diagram_of_isFiniteType` yields the
equivalence `h.diagram.IsTwoFinite ↔ TauCeti.IsFiniteType B.cartanCompanion` for acyclic
diagrams.

## Main results

* `Matrix.IsSkewSymmetrizer.isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite`: an acyclic
  2-finite skew-symmetrizable integer matrix over a finite index type has a finite-type Cartan
  companion.
* `Matrix.IsSkewSymmetrizer.isTwoFinite_diagram_iff_isFiniteType_of_isAcyclic`: an acyclic exchange
  diagram is 2-finite if and only if its Cartan companion is of finite type.
* `TauCeti.ExchangeMatrix.isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite` and
  `TauCeti.ExchangeMatrix.isTwoFinite_iff_isFiniteType_of_isAcyclic`: the bundled `ExchangeMatrix`
  counterparts for square exchange matrices.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Invent. Math. 154 (2003), 63–121. Proposition 9.3 (a 2-finite tree diagram is an orientation of
  a Dynkin diagram, proved by excluding the extended Dynkin trees of Figure 8) is the direct source
  for the connected case; Theorem 1.8 is the finite type classification it contributes to.
-/

public section

open Matrix TauCeti

namespace Matrix.IsSkewSymmetrizer

section TripleEdge

variable {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ}

private def g2Map (v u w : K) : Fin 3 → K
  | ⟨0, _⟩ => v
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => w

private theorem not_adj_of_weight_eq_three [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) (htwo : h.diagram.IsTwoFinite)
    {u v : K} (huv : h.diagram.weight u v = 3) {w : K} (hwv : w ≠ v) :
    ¬h.diagram.graph.Adj u w := by
  intro huw
  have hadj : h.diagram.graph.Adj u v :=
    (h.diagram.graph_adj_iff_weight_pos u v).mpr (by rw [huv]; norm_num)
  have hvw_not : ¬h.diagram.graph.Adj v w := hacyc.not_adj_of_adj_of_adj hadj.symm huw
  have hmul := htwo.mul_weight_le_three_of_not_adj hadj.symm huw hwv.symm hvw_not
  rw [ExchangeDiagram.weight_symm, huv] at hmul
  have hw1 : h.diagram.weight u w = 1 := by
    rcases h.diagram_weight_mem_of_adj_of_isTwoFinite htwo huw with h1 | h2 | h3 <;> linarith
  have hinj : Function.Injective (g2Map v u w) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [g2Map] at hab <;>
      first | rfl | exact absurd hab hadj.ne | exact absurd hab.symm hadj.ne |
        exact absurd hab hwv.symm | exact absurd hab.symm hwv.symm |
        exact absurd hab huw.ne | exact absurd hab.symm huw.ne
  refine ExchangeDiagram.not_isTwoFinite_affineG2 (Γ := h.diagram.subdiagram (g2Map v u w))
    (fun i j ↦ ?_) (htwo.subdiagram hinj)
  rw [ExchangeDiagram.subdiagram_weight]
  fin_cases i <;> fin_cases j <;> dsimp only [g2Map] <;>
    simp only [ExchangeDiagram.affineG2Weight_apply, Fin.isValue]
  all_goals first
    | exact h.diagram.weight_self _
    | exact huv
    | exact (ExchangeDiagram.weight_symm _ _ _).trans huv
    | exact hw1
    | exact (ExchangeDiagram.weight_symm _ _ _).trans hw1
    | exact h.diagram.weight_eq_zero_of_not_adj hvw_not
    | exact h.diagram.weight_eq_zero_of_not_adj (fun h' ↦ hvw_not h'.symm)

/-- A 2-finite tree diagram with a triple edge `u - v` has no other vertices. -/
private theorem forall_eq_or_eq_of_weight_eq_three [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    {u v : K} (huv : h.diagram.weight u v = 3) : ∀ k : K, k = u ∨ k = v := by
  have hvu : h.diagram.weight v u = 3 := (ExchangeDiagram.weight_symm _ u v).trans huv
  intro k
  let H : h.diagram.graph.Subgraph := (⊤ : h.diagram.graph.Subgraph).induce ({u, v} : Set K)
  have hclosed : ∀ a ∈ H.verts, ∀ b, h.diagram.graph.Adj a b → H.Adj a b := fun a ha b hab ↦ by
    have ha' : a = u ∨ a = v := by simpa [H] using ha
    have hb' : b = u ∨ b = v := by
      rcases ha' with rfl | rfl
      · by_contra hb; push Not at hb
        exact h.not_adj_of_weight_eq_three htree.isAcyclic htwo huv hb.2 hab
      · by_contra hb; push Not at hb
        exact h.not_adj_of_weight_eq_three htree.isAcyclic htwo hvu hb.1 hab
    simpa [H, ha', hb'] using hab
  simpa [H, eq_comm] using
    (htree.connected.preconnected u k).mem_subgraphVerts hclosed (by simp [H])

/-- A 2-finite tree diagram with a triple edge has at most two vertices, so its Cartan companion
is of finite type by the rank-two criterion. -/
private theorem isFiniteType_of_exists_weight_eq_three [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    {u v : K} (huv : h.diagram.weight u v = 3) :
    TauCeti.IsFiniteType B.cartanCompanion := by
  have hcover := h.forall_eq_or_eq_of_weight_eq_three htree htwo huv
  have hsurj : Function.Surjective ![u, v] := fun k ↦ by
    rcases hcover k with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have : Finite K := Finite.of_surjective _ hsurj
  have hcard : Nat.card K ≤ 2 := by
    simpa using Nat.card_le_card_of_surjective _ hsurj
  refine (h.isFiniteType_cartanCompanion_iff_of_card_le_two hcard).mpr fun i j hij ↦ ?_
  simpa [matrixMutationWord_nil] using (h.isTwoFinite_diagram_iff.mp htwo) [] i j hij

end TripleEdge

section SimplyLaced

variable {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ}

private theorem isSimplyLaced_of_weight_le_one [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (hle1 : ∀ a b, h.diagram.weight a b ≤ 1) : B.cartanCompanion.IsSimplyLaced := by
  intro i j hij
  by_cases h0 : B.cartanCompanion i j = 0
  · exact Or.inl h0
  · have hadj : h.diagram.graph.Adj i j :=
      h.diagram_graph_adj_iff.mpr
        ⟨hij, fun hb0 ↦ (B.cartanCompanion_apply_eq_zero_iff i j).not.mp h0 ⟨hij, hb0⟩⟩
    exact Or.inr (h.cartanCompanion_eq_neg_one_of_diagram_weight_eq_one hij
      (le_antisymm (hle1 i j) (h.one_le_diagram_weight_of_adj hadj)))

private theorem degree_le_three_of_isSimplyLaced [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    [SimpleGraph.LocallyFinite h.diagram.graph]
    (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hsl : ∀ a b, h.diagram.weight a b ≤ 1) (c : K) : h.diagram.graph.degree c ≤ 3 := by
  by_contra hc
  have hc4 : 4 ≤ h.diagram.graph.degree c := by omega
  obtain ⟨x, hx_inj, hx_adj⟩ := h.diagram.graph.exists_injective_adj_of_le_degree hc4
  have hx_w (r : Fin 4) : h.diagram.weight c (x r) = 1 :=
    le_antisymm (hsl c (x r)) (h.one_le_diagram_weight_of_adj (hx_adj r))
  let f : Fin 5 → K
    | ⟨0, _⟩ => c
    | ⟨1, _⟩ => x 0
    | ⟨2, _⟩ => x 1
    | ⟨3, _⟩ => x 2
    | ⟨4, _⟩ => x 3
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab <;>
      first | rfl | exact absurd hab (hx_adj _).ne | exact absurd hab.symm (hx_adj _).ne |
        exact absurd (hx_inj hab) (by decide)
  refine ExchangeDiagram.not_isTwoFinite_affineD4 (Γ := h.diagram.subdiagram f)
    (fun a b ↦ ?_) (htwo.subdiagram hf_inj)
  rw [ExchangeDiagram.subdiagram_weight]
  fin_cases a <;> fin_cases b <;> dsimp only [f] <;>
    simp only [ExchangeDiagram.affineD4Weight_apply, Fin.isValue]
  all_goals first
    | exact h.diagram.weight_self _
    | exact hx_w _
    | exact (ExchangeDiagram.weight_symm _ _ _).trans (hx_w _)
    | exact h.diagram.weight_eq_zero_of_not_adj
        (htree.isAcyclic.not_adj_of_adj_of_adj (hx_adj _).symm (hx_adj _))

private def doubleForkMap {G : SimpleGraph K} {c₁ c₂ : K} (n : ℕ) (p : G.Walk c₁ c₂)
    (d₁ d₂ : Fin 2 → K) (i : Fin (n + 6)) : K :=
  if i.val = 0 then c₁ else if i.val = 1 then d₁ 0 else if i.val = 2 then d₁ 1
  else if i.val ≤ n + 3 then p.getVert (i.val - 2)
  else if i.val = n + 4 then d₂ 0 else d₂ 1

private lemma doubleForkMap_zero {G : SimpleGraph K} {c₁ c₂ : K} (n : ℕ) (p : G.Walk c₁ c₂)
    (d₁ d₂ : Fin 2 → K) {i : Fin (n + 6)} (hi : i.val = 0) :
    doubleForkMap n p d₁ d₂ i = c₁ := by simp [doubleForkMap, hi]

private lemma doubleForkMap_one {G : SimpleGraph K} {c₁ c₂ : K} (n : ℕ) (p : G.Walk c₁ c₂)
    (d₁ d₂ : Fin 2 → K) {i : Fin (n + 6)} (hi : i.val = 1) :
    doubleForkMap n p d₁ d₂ i = d₁ 0 := by simp [doubleForkMap, hi]

private lemma doubleForkMap_two {G : SimpleGraph K} {c₁ c₂ : K} (n : ℕ) (p : G.Walk c₁ c₂)
    (d₁ d₂ : Fin 2 → K) {i : Fin (n + 6)} (hi : i.val = 2) :
    doubleForkMap n p d₁ d₂ i = d₁ 1 := by simp [doubleForkMap, hi]

private lemma doubleForkMap_mid {G : SimpleGraph K} {c₁ c₂ : K} (n : ℕ) (p : G.Walk c₁ c₂)
    (d₁ d₂ : Fin 2 → K) {i : Fin (n + 6)} (hi3 : 3 ≤ i.val) (hile : i.val ≤ n + 3) :
    doubleForkMap n p d₁ d₂ i = p.getVert (i.val - 2) := by
  dsimp [doubleForkMap]; split_ifs <;> first | (exfalso; omega) | rfl

private lemma doubleForkMap_four {G : SimpleGraph K} {c₁ c₂ : K} (n : ℕ) (p : G.Walk c₁ c₂)
    (d₁ d₂ : Fin 2 → K) {i : Fin (n + 6)} (hi : i.val = n + 4) :
    doubleForkMap n p d₁ d₂ i = d₂ 0 := by
  dsimp [doubleForkMap]; split_ifs <;> first | (exfalso; omega) | rfl

private lemma doubleForkMap_five {G : SimpleGraph K} {c₁ c₂ : K} (n : ℕ) (p : G.Walk c₁ c₂)
    (d₁ d₂ : Fin 2 → K) {i : Fin (n + 6)} (hi : i.val = n + 5) :
    doubleForkMap n p d₁ d₂ i = d₂ 1 := by
  dsimp [doubleForkMap]; split_ifs <;> first | (exfalso; omega) | rfl

private theorem doubleForkMap_lt_three_ne_ge_three {G : SimpleGraph K} {c₁ c₂ : K}
    {d₁ d₂ : Fin 2 → K} {n : ℕ} {p : G.Walk c₁ c₂} (hp : p.IsPath) (hlen : p.length = n + 1)
    (hd₁_off : ∀ r, d₁ r ∉ p.support) (hd₂_off : ∀ r, d₂ r ∉ p.support)
    (hd₁₂ : ∀ r₁ r₂, d₁ r₁ ≠ d₂ r₂) {i j : Fin (n + 6)} (hi : i.val < 3) (hj : 3 ≤ j.val) :
    doubleForkMap n p d₁ d₂ i ≠ doubleForkMap n p d₁ d₂ j := by
  intro hij
  have hi012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases le_or_gt j.val (n + 3) with hjle | hjgt
  · rw [doubleForkMap_mid n p d₁ d₂ hj hjle] at hij
    rcases hi012 with hi0 | hi1 | hi2
    · rw [doubleForkMap_zero n p d₁ d₂ hi0] at hij
      exact mt (hp.getVert_eq_start_iff (by omega)).mp (by omega) hij.symm
    · rw [doubleForkMap_one n p d₁ d₂ hi1] at hij
      exact hd₁_off 0 (hij ▸ p.getVert_mem_support _)
    · rw [doubleForkMap_two n p d₁ d₂ hi2] at hij
      exact hd₁_off 1 (hij ▸ p.getVert_mem_support _)
  · have hj45 : j.val = n + 4 ∨ j.val = n + 5 := by omega
    rcases hj45 with hj4 | hj5
    · rw [doubleForkMap_four n p d₁ d₂ hj4] at hij
      rcases hi012 with hi0 | hi1 | hi2
      · rw [doubleForkMap_zero n p d₁ d₂ hi0] at hij
        exact hd₂_off 0 (hij ▸ p.start_mem_support)
      · rw [doubleForkMap_one n p d₁ d₂ hi1] at hij; exact hd₁₂ 0 0 hij
      · rw [doubleForkMap_two n p d₁ d₂ hi2] at hij; exact hd₁₂ 1 0 hij
    · rw [doubleForkMap_five n p d₁ d₂ hj5] at hij
      rcases hi012 with hi0 | hi1 | hi2
      · rw [doubleForkMap_zero n p d₁ d₂ hi0] at hij
        exact hd₂_off 1 (hij ▸ p.start_mem_support)
      · rw [doubleForkMap_one n p d₁ d₂ hi1] at hij; exact hd₁₂ 0 1 hij
      · rw [doubleForkMap_two n p d₁ d₂ hi2] at hij; exact hd₁₂ 1 1 hij

private theorem doubleForkMap_injective {G : SimpleGraph K} {c₁ c₂ : K}
    {d₁ d₂ : Fin 2 → K} {n : ℕ} {p : G.Walk c₁ c₂} (hp : p.IsPath) (hlen : p.length = n + 1)
    (hd₁_inj : Function.Injective d₁) (hd₁_off : ∀ r, d₁ r ∉ p.support)
    (hd₂_inj : Function.Injective d₂) (hd₂_off : ∀ r, d₂ r ∉ p.support)
    (hd₁₂ : ∀ r₁ r₂, d₁ r₁ ≠ d₂ r₂) :
    Function.Injective (doubleForkMap n p d₁ d₂) := by
  intro i j hij
  rcases lt_or_ge i.val 3 with hi3 | hi3 <;> rcases lt_or_ge j.val 3 with hj3 | hj3
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi0 | hi1 | hi2 <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj0 | hj1 | hj2
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [doubleForkMap_zero _ _ _ _ hi0, doubleForkMap_one _ _ _ _ hj1] at hij
      exact (hd₁_off 0 (hij ▸ p.start_mem_support)).elim
    · rw [doubleForkMap_zero _ _ _ _ hi0, doubleForkMap_two _ _ _ _ hj2] at hij
      exact (hd₁_off 1 (hij ▸ p.start_mem_support)).elim
    · rw [doubleForkMap_one _ _ _ _ hi1, doubleForkMap_zero _ _ _ _ hj0] at hij
      exact (hd₁_off 0 (hij.symm ▸ p.start_mem_support)).elim
    · exact Fin.ext (hi1.trans hj1.symm)
    · rw [doubleForkMap_one _ _ _ _ hi1, doubleForkMap_two _ _ _ _ hj2] at hij
      exact absurd (hd₁_inj hij) (by decide)
    · rw [doubleForkMap_two _ _ _ _ hi2, doubleForkMap_zero _ _ _ _ hj0] at hij
      exact (hd₁_off 1 (hij.symm ▸ p.start_mem_support)).elim
    · rw [doubleForkMap_two _ _ _ _ hi2, doubleForkMap_one _ _ _ _ hj1] at hij
      exact absurd (hd₁_inj hij.symm) (by decide)
    · exact Fin.ext (hi2.trans hj2.symm)
  · exact absurd hij (doubleForkMap_lt_three_ne_ge_three hp hlen hd₁_off hd₂_off hd₁₂ hi3 hj3)
  · exact absurd hij.symm (doubleForkMap_lt_three_ne_ge_three hp hlen hd₁_off hd₂_off hd₁₂ hj3 hi3)
  · rcases le_or_gt i.val (n + 3) with hile | higt <;>
      rcases le_or_gt j.val (n + 3) with hjle | hjgt
    · rw [doubleForkMap_mid _ _ _ _ hi3 hile, doubleForkMap_mid _ _ _ _ hj3 hjle] at hij
      have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hij
      exact Fin.ext (by omega)
    · rw [doubleForkMap_mid _ _ _ _ hi3 hile] at hij
      rcases (by omega : j.val = n + 4 ∨ j.val = n + 5) with hj4 | hj5
      · rw [doubleForkMap_four _ _ _ _ hj4] at hij
        exact (hd₂_off 0 (hij ▸ p.getVert_mem_support _)).elim
      · rw [doubleForkMap_five _ _ _ _ hj5] at hij
        exact (hd₂_off 1 (hij ▸ p.getVert_mem_support _)).elim
    · rw [doubleForkMap_mid _ _ _ _ hj3 hjle] at hij
      rcases (by omega : i.val = n + 4 ∨ i.val = n + 5) with hi4 | hi5
      · rw [doubleForkMap_four _ _ _ _ hi4] at hij
        exact (hd₂_off 0 (hij.symm ▸ p.getVert_mem_support _)).elim
      · rw [doubleForkMap_five _ _ _ _ hi5] at hij
        exact (hd₂_off 1 (hij.symm ▸ p.getVert_mem_support _)).elim
    · rcases (by omega : i.val = n + 4 ∨ i.val = n + 5) with hi4 | hi5 <;>
        rcases (by omega : j.val = n + 4 ∨ j.val = n + 5) with hj4 | hj5
      · exact Fin.ext (hi4.trans hj4.symm)
      · rw [doubleForkMap_four _ _ _ _ hi4, doubleForkMap_five _ _ _ _ hj5] at hij
        exact absurd (hd₂_inj hij) (by decide)
      · rw [doubleForkMap_five _ _ _ _ hi5, doubleForkMap_four _ _ _ _ hj4] at hij
        exact absurd (hd₂_inj hij.symm) (by decide)
      · exact Fin.ext (hi5.trans hj5.symm)

private theorem doubleForkMap_weight_eq_of_lt_of_eq_zero (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {c₁ c₂ : K} {d₁ d₂ : Fin 2 → K} {n : ℕ}
    {p : h.diagram.graph.Walk c₁ c₂} (hp : p.IsPath) (hlen : p.length = n + 1)
    (hd₁_adj : ∀ r, h.diagram.graph.Adj c₁ (d₁ r))
    (hd₂_adj : ∀ r, h.diagram.graph.Adj c₂ (d₂ r)) (hd₂_off : ∀ r, d₂ r ∉ p.support)
    (hw_eq1 : ∀ ⦃a b : K⦄, h.diagram.graph.Adj a b → h.diagram.weight a b = 1)
    {i j : Fin (n + 6)} (hij : i.val < j.val) (hi0 : i.val = 0) :
    h.diagram.weight (doubleForkMap n p d₁ d₂ i) (doubleForkMap n p d₁ d₂ j) =
      ExchangeDiagram.doubleForkWeight n i j := by
  have hd₂_pen (r : Fin 2) : d₂ r ≠ p.penultimate :=
    fun heq ↦ hd₂_off r (heq ▸ p.getVert_mem_support (p.length - 1))
  rw [doubleForkMap_zero n p d₁ d₂ hi0, ExchangeDiagram.doubleForkWeight_of_lt n hij]
  rcases lt_or_ge j.val 4 with hj4 | hj4
  · rcases (by omega : j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with hj1 | hj2 | hj3
    · rw [doubleForkMap_one n p d₁ d₂ hj1, hw_eq1 (hd₁_adj 0)]
      split_ifs <;> first | (exfalso; omega) | rfl
    · rw [doubleForkMap_two n p d₁ d₂ hj2, hw_eq1 (hd₁_adj 1)]
      split_ifs <;> first | (exfalso; omega) | rfl
    · have hj' : j.val - 2 = 0 + 1 := by omega
      have hpos : 0 < p.length := by omega
      have hw0 : h.diagram.weight c₁ (p.getVert (0 + 1)) = 1 := by
        simpa [p.getVert_zero] using hw_eq1 (p.adj_getVert_succ hpos)
      rw [doubleForkMap_mid n p d₁ d₂ (by omega) (by omega), hj', hw0]
      split_ifs <;> first | (exfalso; omega) | rfl
  · rcases le_or_gt j.val (n + 3) with hjle | hjgt
    · rw [doubleForkMap_mid n p d₁ d₂ (by omega) hjle]
      have hadj := hacyc.adj_getVert_iff_succ hp (i := 0) (j := j.val - 2)
        (Nat.zero_le _) (by omega)
      have hno : ¬h.diagram.graph.Adj c₁ (p.getVert (j.val - 2)) := fun hc ↦ by
        have hc' : h.diagram.graph.Adj (p.getVert 0) (p.getVert (j.val - 2)) := by
          simpa [p.getVert_zero] using hc
        exact (by omega : ¬(0 + 1 = j.val - 2 ∨ j.val - 2 + 1 = 0)) (hadj.mp hc')
      rw [h.diagram.weight_eq_zero_of_not_adj hno]
      split_ifs <;> first | (exfalso; omega) | rfl
    · have hno (r : Fin 2) : ¬h.diagram.graph.Adj c₁ (d₂ r) := fun hc ↦ by
        have hc' : h.diagram.graph.Adj (p.getVert 0) (d₂ r) := by
          simpa [p.getVert_zero] using hc
        exact (by omega : 0 ≠ p.length) ((hacyc.adj_getVert_iff_eq_length hp (hd₂_adj r)
          (hd₂_pen r) (j := 0) (Nat.zero_le _)).mp hc'.symm)
      rcases (by omega : j.val = n + 4 ∨ j.val = n + 5) with hj4' | hj5
      · rw [doubleForkMap_four n p d₁ d₂ hj4', h.diagram.weight_eq_zero_of_not_adj (hno 0)]
        split_ifs <;> first | (exfalso; omega) | rfl
      · rw [doubleForkMap_five n p d₁ d₂ hj5, h.diagram.weight_eq_zero_of_not_adj (hno 1)]
        split_ifs <;> first | (exfalso; omega) | rfl

private theorem doubleForkMap_weight_eq_of_lt_of_eq_one_or_eq_two (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {c₁ c₂ : K} {d₁ d₂ : Fin 2 → K} {n : ℕ}
    {p : h.diagram.graph.Walk c₁ c₂} (hp : p.IsPath) (hlen : p.length = n + 1)
    (hd₁_adj : ∀ r, h.diagram.graph.Adj c₁ (d₁ r)) (hd₁_off : ∀ r, d₁ r ∉ p.support)
    (hd₂_adj : ∀ r, h.diagram.graph.Adj c₂ (d₂ r)) (hd₂_off : ∀ r, d₂ r ∉ p.support)
    {i j : Fin (n + 6)} (hij : i.val < j.val) (hi12 : i.val = 1 ∨ i.val = 2) :
    h.diagram.weight (doubleForkMap n p d₁ d₂ i) (doubleForkMap n p d₁ d₂ j) =
      ExchangeDiagram.doubleForkWeight n i j := by
  have hd₁_snd (r : Fin 2) : d₁ r ≠ p.snd := fun heq ↦ hd₁_off r (heq ▸ p.getVert_mem_support 1)
  rw [ExchangeDiagram.doubleForkWeight_of_lt n hij]
  have hi0 : i.val ≠ 0 := by omega
  have hi3 : ¬(3 ≤ i.val) := by omega
  have hin : i.val ≠ n + 3 := by omega
  simp only [hi0, false_and, hi3, hin, or_self, ↓reduceIte]
  rcases eq_or_ne j.val 2 with hj2 | hj2
  · have hi1 : i.val = 1 := by omega
    rw [doubleForkMap_one n p d₁ d₂ hi1, doubleForkMap_two n p d₁ d₂ hj2]
    exact h.diagram.weight_eq_zero_of_not_adj
      (hacyc.not_adj_of_adj_of_adj (hd₁_adj 0).symm (hd₁_adj 1))
  · rcases le_or_gt j.val (n + 3) with hjle | hjgt
    · rw [doubleForkMap_mid n p d₁ d₂ (by omega) hjle]
      have hno (r : Fin 2) := mt (hacyc.adj_getVert_iff_eq_zero hp (hd₁_adj r) (hd₁_snd r)
        (j := j.val - 2) (by omega)).mp (by omega)
      rcases hi12 with hi1 | hi2
      · rw [doubleForkMap_one n p d₁ d₂ hi1]; exact h.diagram.weight_eq_zero_of_not_adj (hno 0)
      · rw [doubleForkMap_two n p d₁ d₂ hi2]; exact h.diagram.weight_eq_zero_of_not_adj (hno 1)
    · have hno (r₁ r₂ : Fin 2) := hacyc.not_adj_of_adj_start_of_adj_end (hd₁_adj r₁)
        (hd₁_off r₁) (hd₂_adj r₂) (hd₂_off r₂)
      rcases (by omega : j.val = n + 4 ∨ j.val = n + 5) with hj4 | hj5 <;>
        rcases hi12 with hi1 | hi2
      · rw [doubleForkMap_one n p d₁ d₂ hi1, doubleForkMap_four n p d₁ d₂ hj4]
        exact h.diagram.weight_eq_zero_of_not_adj (hno 0 0)
      · rw [doubleForkMap_two n p d₁ d₂ hi2, doubleForkMap_four n p d₁ d₂ hj4]
        exact h.diagram.weight_eq_zero_of_not_adj (hno 1 0)
      · rw [doubleForkMap_one n p d₁ d₂ hi1, doubleForkMap_five n p d₁ d₂ hj5]
        exact h.diagram.weight_eq_zero_of_not_adj (hno 0 1)
      · rw [doubleForkMap_two n p d₁ d₂ hi2, doubleForkMap_five n p d₁ d₂ hj5]
        exact h.diagram.weight_eq_zero_of_not_adj (hno 1 1)

private theorem doubleForkMap_weight_eq_of_lt_of_three_le_of_le (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {c₁ c₂ : K} {d₁ d₂ : Fin 2 → K} {n : ℕ}
    {p : h.diagram.graph.Walk c₁ c₂} (hp : p.IsPath) (hlen : p.length = n + 1)
    (hd₂_adj : ∀ r, h.diagram.graph.Adj c₂ (d₂ r)) (hd₂_off : ∀ r, d₂ r ∉ p.support)
    (hw_eq1 : ∀ ⦃a b : K⦄, h.diagram.graph.Adj a b → h.diagram.weight a b = 1)
    {i j : Fin (n + 6)} (hij : i.val < j.val) (hi3 : 3 ≤ i.val) (hile : i.val ≤ n + 3) :
    h.diagram.weight (doubleForkMap n p d₁ d₂ i) (doubleForkMap n p d₁ d₂ j) =
      ExchangeDiagram.doubleForkWeight n i j := by
  have hd₂_pen (r : Fin 2) : d₂ r ≠ p.penultimate :=
    fun heq ↦ hd₂_off r (heq ▸ p.getVert_mem_support (p.length - 1))
  rw [doubleForkMap_mid n p d₁ d₂ hi3 hile, ExchangeDiagram.doubleForkWeight_of_lt n hij]
  rcases le_or_gt j.val (n + 3) with hjle | hjgt
  · rw [doubleForkMap_mid n p d₁ d₂ (by omega) hjle]
    have hadj := hacyc.adj_getVert_iff_succ hp (i := i.val - 2) (j := j.val - 2)
      (by omega) (by omega)
    by_cases hsucc : j.val = i.val + 1
    · have hsucc' : i.val - 2 + 1 = j.val - 2 := by omega
      rw [← hsucc', hw_eq1 (p.adj_getVert_succ (by omega))]
      split_ifs <;> first | (exfalso; omega) | rfl
    · have hno : ¬h.diagram.graph.Adj (p.getVert (i.val - 2)) (p.getVert (j.val - 2)) :=
        fun hc ↦ hsucc (by rcases hadj.mp hc with hc' | hc' <;> omega)
      rw [h.diagram.weight_eq_zero_of_not_adj hno]
      split_ifs <;> first | (exfalso; omega) | rfl
  · have hj45 : j.val = n + 4 ∨ j.val = n + 5 := by omega
    by_cases hic2 : i.val = n + 3
    · have hpt : p.getVert (i.val - 2) = c₂ := by
        have hidx : i.val - 2 = p.length := by omega
        rw [hidx, p.getVert_length]
      rcases hj45 with hj4 | hj5
      · rw [doubleForkMap_four n p d₁ d₂ hj4, hpt, hw_eq1 (hd₂_adj 0)]
        split_ifs <;> first | (exfalso; omega) | rfl
      · rw [doubleForkMap_five n p d₁ d₂ hj5, hpt, hw_eq1 (hd₂_adj 1)]
        split_ifs <;> first | (exfalso; omega) | rfl
    · have hno (r : Fin 2) : ¬h.diagram.graph.Adj (p.getVert (i.val - 2)) (d₂ r) := fun hc ↦
        hic2 (by have := (hacyc.adj_getVert_iff_eq_length hp (hd₂_adj r) (hd₂_pen r)
          (j := i.val - 2) (by omega)).mp hc.symm; omega)
      rcases hj45 with hj4 | hj5
      · rw [doubleForkMap_four n p d₁ d₂ hj4, h.diagram.weight_eq_zero_of_not_adj (hno 0)]
        split_ifs <;> first | (exfalso; omega) | rfl
      · rw [doubleForkMap_five n p d₁ d₂ hj5, h.diagram.weight_eq_zero_of_not_adj (hno 1)]
        split_ifs <;> first | (exfalso; omega) | rfl

private theorem doubleForkMap_weight_eq_of_lt (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {c₁ c₂ : K} {d₁ d₂ : Fin 2 → K} {n : ℕ}
    {p : h.diagram.graph.Walk c₁ c₂} (hp : p.IsPath) (hlen : p.length = n + 1)
    (hd₁_adj : ∀ r, h.diagram.graph.Adj c₁ (d₁ r)) (hd₁_off : ∀ r, d₁ r ∉ p.support)
    (hd₂_adj : ∀ r, h.diagram.graph.Adj c₂ (d₂ r)) (hd₂_off : ∀ r, d₂ r ∉ p.support)
    (hw_eq1 : ∀ ⦃a b : K⦄, h.diagram.graph.Adj a b → h.diagram.weight a b = 1)
    {i j : Fin (n + 6)} (hij : i.val < j.val) :
    h.diagram.weight (doubleForkMap n p d₁ d₂ i) (doubleForkMap n p d₁ d₂ j) =
      ExchangeDiagram.doubleForkWeight n i j := by
  rcases lt_or_ge i.val 3 with hi3 | hi3
  · rcases eq_or_ne i.val 0 with hi0 | hi0
    · exact doubleForkMap_weight_eq_of_lt_of_eq_zero h hacyc hp hlen hd₁_adj hd₂_adj hd₂_off
        hw_eq1 hij hi0
    · exact doubleForkMap_weight_eq_of_lt_of_eq_one_or_eq_two h hacyc hp hlen hd₁_adj hd₁_off
        hd₂_adj hd₂_off hij (by omega)
  · rcases le_or_gt i.val (n + 3) with hile | _
    · exact doubleForkMap_weight_eq_of_lt_of_three_le_of_le h hacyc hp hlen hd₂_adj hd₂_off hw_eq1
        hij hi3 hile
    · have hi4 : i.val = n + 4 := by omega
      have hj5 : j.val = n + 5 := by omega
      rw [doubleForkMap_four n p d₁ d₂ hi4, doubleForkMap_five n p d₁ d₂ hj5,
        ExchangeDiagram.doubleForkWeight_of_lt n hij]
      have hno : ¬h.diagram.graph.Adj (d₂ 0) (d₂ 1) :=
        hacyc.not_adj_of_adj_of_adj (hd₂_adj 0).symm (hd₂_adj 1)
      rw [h.diagram.weight_eq_zero_of_not_adj hno]
      split_ifs <;> first | (exfalso; omega) | rfl

private theorem unique_degree_three_of_isSimplyLaced [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    [SimpleGraph.LocallyFinite h.diagram.graph]
    (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hsl : ∀ a b, h.diagram.weight a b ≤ 1) {c₁ c₂ : K}
    (hc₁ : h.diagram.graph.degree c₁ = 3) (hc₂ : h.diagram.graph.degree c₂ = 3) :
    c₁ = c₂ := by
  by_contra hne
  obtain ⟨p, hp⟩ := (htree.connected.preconnected c₁ c₂).exists_isPath
  have hpos : 0 < p.length := by
    by_contra h0; exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0))
  obtain ⟨n, hn⟩ : ∃ n, p.length = n + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨d₁, hd₁_inj, hd₁_adj, hd₁_ne⟩ :=
    h.diagram.graph.exists_injective_adj_ne_of_lt_degree
      (by omega : 2 < h.diagram.graph.degree c₁) p.snd
  obtain ⟨d₂, hd₂_inj, hd₂_adj, hd₂_ne⟩ :=
    h.diagram.graph.exists_injective_adj_ne_of_lt_degree
      (by omega : 2 < h.diagram.graph.degree c₂) p.penultimate
  have hd₁_off (r : Fin 2) : d₁ r ∉ p.support := fun hm ↦
    hd₁_ne r (htree.isAcyclic.eq_snd_of_adj_start hp (hd₁_adj r) hm)
  have hd₂_off (r : Fin 2) : d₂ r ∉ p.support := fun hm ↦ hd₂_ne r (by
    have hm' : d₂ r ∈ p.reverse.support := by simpa using hm
    simpa [SimpleGraph.Walk.penultimate] using
      htree.isAcyclic.eq_snd_of_adj_start hp.reverse (hd₂_adj r) hm')
  have hd₁₂ (r₁ r₂ : Fin 2) : d₁ r₁ ≠ d₂ r₂ :=
    htree.isAcyclic.ne_of_adj_start_of_adj_end hne (hd₁_adj r₁) (hd₁_off r₁) (hd₂_adj r₂)
  have hw_eq1 : ∀ ⦃a b : K⦄, h.diagram.graph.Adj a b → h.diagram.weight a b = 1 :=
    fun a b hadj ↦ le_antisymm (hsl a b) (h.one_le_diagram_weight_of_adj hadj)
  have hinj := doubleForkMap_injective hp hn hd₁_inj hd₁_off hd₂_inj hd₂_off hd₁₂
  refine ExchangeDiagram.not_isTwoFinite_doubleFork n
    (Γ := h.diagram.subdiagram (doubleForkMap n p d₁ d₂))
    (ExchangeDiagram.weight_eq_of_forall_lt _ (ExchangeDiagram.doubleForkWeight_symm n)
      (ExchangeDiagram.doubleForkWeight_self n) fun i j hij ↦ ?_) (htwo.subdiagram hinj)
  rw [ExchangeDiagram.subdiagram_weight]
  exact doubleForkMap_weight_eq_of_lt h htree.isAcyclic hp hn hd₁_adj hd₁_off
    hd₂_adj hd₂_off hw_eq1 hij

private theorem star_subdiagram_weight [DecidableEq K] (h : B.IsSkewSymmetrizer s) {ℓ : Fin 3 → ℕ}
    (e : K ≃ StarIndex ℓ) (he : ∀ i j, B.cartanCompanion i j = starCartanMatrix ℓ (e i) (e j))
    {m : ℕ} (g : Fin m → StarIndex ℓ) (hg : Function.Injective g) {x y : Fin m} (hxy : x ≠ y) :
    (h.diagram.subdiagram (e.symm ∘ g)).weight x y = (starCartanMatrix ℓ (g x) (g y) : ℝ) ^ 2 := by
  rw [ExchangeDiagram.subdiagram_weight]
  dsimp only [Function.comp_apply]
  have hne : e.symm (g x) ≠ e.symm (g y) := (e.symm.injective.comp hg).ne hxy
  rw [h.diagram_weight_eq_cartanCompanion_mul hne, he, he, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  have hcomm : starCartanMatrix ℓ (g y) (g x) = starCartanMatrix ℓ (g x) (g y) :=
    congrArg (fun M : Matrix _ _ ℤ ↦ M (g x) (g y)) (starCartanMatrix_transpose (ℓ := ℓ))
  rw [hcomm, ← sq]
  norm_cast

private theorem not_star_of_subdiagram [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (htwo : h.diagram.IsTwoFinite) {ℓ : Fin 3 → ℕ} (e : K ≃ StarIndex ℓ)
    (he : ∀ i j, B.cartanCompanion i j = starCartanMatrix ℓ (e i) (e j))
    {m : ℕ} (g : Fin m → StarIndex ℓ) (hg : Function.Injective g) (w : Fin m → Fin m → ℝ)
    (hnot : ∀ Γ : ExchangeDiagram (Fin m), (∀ x y, Γ.weight x y = w x y) → ¬Γ.IsTwoFinite)
    (hdiag : ∀ x : Fin m, w x x = 0)
    (hoff : ∀ x y : Fin m, x ≠ y → (starCartanMatrix ℓ (g x) (g y) : ℝ) ^ 2 = w x y) :
    False := by
  refine hnot (h.diagram.subdiagram (e.symm ∘ g)) (fun x y ↦ ?_)
    (htwo.subdiagram (e.symm.injective.comp hg))
  by_cases hxy : x = y
  · subst hxy; rw [ExchangeDiagram.subdiagram_weight, ExchangeDiagram.weight_self, hdiag x]
  · rw [star_subdiagram_weight h e he g hg hxy, hoff x y hxy]

private theorem starArmLengths_eq_one_one_or_eq_one_two_and_le_four_of_isTwoFinite [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) (htwo : h.diagram.IsTwoFinite) {ℓ : Fin 3 → ℕ}
    (hpos : ∀ i, 1 ≤ ℓ i) (hmono : Monotone ℓ)
    (e : K ≃ StarIndex ℓ) (he : ∀ i j, B.cartanCompanion i j = starCartanMatrix ℓ (e i) (e j)) :
    (ℓ 0 = 1 ∧ ℓ 1 = 1) ∨ (ℓ 0 = 1 ∧ ℓ 1 = 2 ∧ ℓ 2 ≤ 4) := by
  have ha := hpos 0
  have hab : ℓ 0 ≤ ℓ 1 := hmono (by decide)
  have hbc : ℓ 1 ≤ ℓ 2 := hmono (by decide)
  by_contra hadm
  have hcases : 2 ≤ ℓ 0 ∨ (ℓ 0 = 1 ∧ 3 ≤ ℓ 1) ∨ (ℓ 0 = 1 ∧ ℓ 1 = 2 ∧ 5 ≤ ℓ 2) := by omega
  rcases hcases with ha2 | ⟨_, hb3⟩ | ⟨_, _, hc5⟩
  · let g : Fin 7 → StarIndex ℓ :=
      ![none, some ⟨0, ⟨0, by omega⟩⟩, some ⟨0, ⟨1, by omega⟩⟩,
        some ⟨1, ⟨0, by omega⟩⟩, some ⟨1, ⟨1, by omega⟩⟩,
        some ⟨2, ⟨0, by omega⟩⟩, some ⟨2, ⟨1, by omega⟩⟩]
    have hg : Function.Injective g :=
      fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp [g] at hxy ⊢
    exact not_star_of_subdiagram h htwo e he g hg ExchangeDiagram.affineE6Weight
      (fun Γ hw ↦ ExchangeDiagram.not_isTwoFinite_affineE6 hw)
      (fun x ↦ by fin_cases x <;> simp [ExchangeDiagram.affineE6Weight_apply])
      fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;>
          first | exact absurd rfl hxy | simp [g, ExchangeDiagram.affineE6Weight_apply]
  · let g : Fin 8 → StarIndex ℓ :=
      ![none, some ⟨0, ⟨0, by omega⟩⟩,
        some ⟨1, ⟨0, by omega⟩⟩, some ⟨1, ⟨1, by omega⟩⟩, some ⟨1, ⟨2, by omega⟩⟩,
        some ⟨2, ⟨0, by omega⟩⟩, some ⟨2, ⟨1, by omega⟩⟩, some ⟨2, ⟨2, by omega⟩⟩]
    have hg : Function.Injective g :=
      fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp [g] at hxy ⊢
    exact not_star_of_subdiagram h htwo e he g hg ExchangeDiagram.affineE7Weight
      (fun Γ hw ↦ ExchangeDiagram.not_isTwoFinite_affineE7 hw)
      (fun x ↦ by fin_cases x <;> simp [ExchangeDiagram.affineE7Weight_apply])
      fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;>
          first | exact absurd rfl hxy | simp [g, ExchangeDiagram.affineE7Weight_apply]
  · let g : Fin 9 → StarIndex ℓ :=
      ![none, some ⟨0, ⟨0, by omega⟩⟩,
        some ⟨1, ⟨0, by omega⟩⟩, some ⟨1, ⟨1, by omega⟩⟩,
        some ⟨2, ⟨0, by omega⟩⟩, some ⟨2, ⟨1, by omega⟩⟩, some ⟨2, ⟨2, by omega⟩⟩,
        some ⟨2, ⟨3, by omega⟩⟩, some ⟨2, ⟨4, by omega⟩⟩]
    have hg : Function.Injective g :=
      fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp [g] at hxy ⊢
    exact not_star_of_subdiagram h htwo e he g hg ExchangeDiagram.affineE8Weight
      (fun Γ hw ↦ ExchangeDiagram.not_isTwoFinite_affineE8 hw)
      (fun x ↦ by fin_cases x <;> simp [ExchangeDiagram.affineE8Weight_apply])
      fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;>
          first | exact absurd rfl hxy | simp [g, ExchangeDiagram.affineE8Weight_apply]

private theorem isFiniteType_of_isSimplyLaced_degree_three [DecidableEq K] [Finite K]
    (h : B.IsSkewSymmetrizer s) [SimpleGraph.LocallyFinite h.diagram.graph]
    (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hsl : ∀ a b, h.diagram.weight a b ≤ 1) (hdeg : ∀ c : K, h.diagram.graph.degree c ≤ 3)
    {c : K} (hc : h.diagram.graph.degree c = 3) :
    TauCeti.IsFiniteType B.cartanCompanion := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hslM : B.cartanCompanion.IsSimplyLaced := h.isSimplyLaced_of_weight_le_one hsl
  have htree' : (diagramGraph B.cartanCompanion).IsTree := h.diagram_graph ▸ htree
  have hdeg_eq (v : K) : (diagramGraph B.cartanCompanion).degree v = h.diagram.graph.degree v := by
    congr! 1; exact h.diagram_graph.symm
  have huniq : ∀ d, (diagramGraph B.cartanCompanion).degree d = 3 → d = c := fun d hd ↦
    h.unique_degree_three_of_isSimplyLaced htree htwo hsl (by rwa [← hdeg_eq d]) hc
  obtain ⟨ℓ, e, hℓ, -, he⟩ := exists_equiv_forall_eq_starCartanMatrix_of_isTree_of_isSimplyLaced
    htree' B.cartanCompanion_apply_self
    (fun _ _ ↦ by simp only [B.cartanCompanion_apply_eq_zero_iff, h.apply_eq_zero_iff]; tauto)
    hslM (fun d ↦ by rw [hdeg_eq d]; exact hdeg d) (by rw [hdeg_eq c]; exact hc) huniq
  let σ : Equiv.Perm (Fin 3) := Tuple.sort ℓ
  have hmono : Monotone (ℓ ∘ σ) := Tuple.monotone_sort ℓ
  let e' : K ≃ StarIndex (ℓ ∘ σ) := e.trans (starIndexCongrArms (σ : Fin 3 ≃ Fin 3) ℓ).symm
  have he' : ∀ i j, B.cartanCompanion i j = starCartanMatrix (ℓ ∘ σ) (e' i) (e' j) := by
    intro i j; rw [he i j, starCartanMatrix_comp_apply (σ : Fin 3 ≃ Fin 3) ℓ]; simp [e']
  have hadm := h.starArmLengths_eq_one_one_or_eq_one_two_and_le_four_of_isTwoFinite htwo
    (fun i ↦ Nat.pos_of_ne_zero (hℓ (σ i))) hmono e' he'
  have hcomp : ℓ ∘ σ = ![ℓ (σ 0), ℓ (σ 1), ℓ (σ 2)] := by funext i; fin_cases i <;> rfl
  have hft_sorted : TauCeti.IsFiniteType (starCartanMatrix (ℓ ∘ σ)) := by
    rw [hcomp]
    exact (isFiniteType_starCartanMatrix_three_iff (hmono (by decide))
      (hmono (by decide))).mpr (Or.inr hadm)
  have hsub : B.cartanCompanion = (starCartanMatrix (ℓ ∘ σ)).submatrix e' e' :=
    Matrix.ext fun i j ↦ by rw [he' i j, Matrix.submatrix_apply]
  rw [hsub]
  exact hft_sorted.submatrix e'.injective

private theorem isFiniteType_of_isSimplyLaced [DecidableEq K] [Finite K] (h : B.IsSkewSymmetrizer s)
    (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hsl : ∀ a b, h.diagram.weight a b ≤ 1) :
    TauCeti.IsFiniteType B.cartanCompanion := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hslM : B.cartanCompanion.IsSimplyLaced := h.isSimplyLaced_of_weight_le_one hsl
  have htree' : (diagramGraph B.cartanCompanion).IsTree := h.diagram_graph ▸ htree
  have hdeg_eq (v : K) :
      (diagramGraph B.cartanCompanion).degree v = h.diagram.graph.degree v := by
    congr! 1; exact h.diagram_graph.symm
  have hdeg : ∀ c : K, h.diagram.graph.degree c ≤ 3 :=
    h.degree_le_three_of_isSimplyLaced htree htwo hsl
  by_cases hbranch : ∃ c : K, h.diagram.graph.degree c = 3
  · obtain ⟨c, hc⟩ := hbranch
    exact h.isFiniteType_of_isSimplyLaced_degree_three htree htwo hsl hdeg hc
  · have hdeg2 : ∀ d : K, (diagramGraph B.cartanCompanion).degree d ≤ 2 := fun d ↦ by
      rw [hdeg_eq d]
      have hd3 : h.diagram.graph.degree d ≤ 3 := hdeg d
      have hd_ne : h.diagram.graph.degree d ≠ 3 := fun h3 ↦ hbranch ⟨d, h3⟩
      omega
    obtain ⟨e, he⟩ :=
      exists_equiv_forall_eq_cartanMatrix_A_of_isTree_of_isSimplyLaced_of_degree_le_two
        htree' B.cartanCompanion_apply_self
        (fun _ _ ↦ by simp only [B.cartanCompanion_apply_eq_zero_iff, h.apply_eq_zero_iff]; tauto)
        hslM hdeg2
    simp only [DynkinType.cartanMatrix_A] at he
    have hsub : B.cartanCompanion = (CartanMatrix.A (Fintype.card K)).submatrix e e :=
      Matrix.ext fun i j ↦ by rw [he i j, Matrix.submatrix_apply]
    rw [hsub]
    exact (isFiniteType_cartanMatrix_A (Fintype.card K)).submatrix e.injective

end SimplyLaced

section PublicAPI

variable {K : Type*} [DecidableEq K] {B : Matrix K K ℤ} {s : K → ℤ}

private theorem isFiniteType_cartanCompanion_of_isTree_of_isTwoFinite [Finite K]
    (h : B.IsSkewSymmetrizer s) (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite) :
    TauCeti.IsFiniteType B.cartanCompanion := by
  by_cases h3 : ∃ u v : K, h.diagram.weight u v = 3
  · obtain ⟨u, v, huv⟩ := h3
    exact h.isFiniteType_of_exists_weight_eq_three htree htwo huv
  · push Not at h3
    by_cases h2 : ∃ u v : K, h.diagram.weight u v = 2
    · obtain ⟨u, v, huv⟩ := h2
      exact h.isFiniteType_cartanCompanion_of_isTree_of_exists_weight_eq_two htree htwo h3 huv
    · push Not at h2
      have hle1 : ∀ a b : K, h.diagram.weight a b ≤ 1 := fun a b ↦ by
        by_cases hadj : h.diagram.graph.Adj a b
        · rcases h.diagram_weight_mem_of_adj_of_isTwoFinite htwo hadj with h1 | h2' | h3'
          · exact h1.le
          · exact absurd h2' (h2 a b)
          · exact absurd h3' (h3 a b)
        · rw [h.diagram.weight_eq_zero_of_not_adj hadj]; norm_num
      exact h.isFiniteType_of_isSimplyLaced htree htwo hle1

/-- **Acyclic 2-finite exchange diagrams are of finite type.** If `B` is a skew-symmetrizable
integer matrix over a finite index type whose exchange diagram is acyclic and 2-finite, then its
Cartan companion `B.cartanCompanion` is of finite type (`TauCeti.IsFiniteType`). -/
theorem isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite [Finite K]
    (h : B.IsSkewSymmetrizer s) (hacyc : h.diagram.graph.IsAcyclic)
    (htwo : h.diagram.IsTwoFinite) :
    TauCeti.IsFiniteType B.cartanCompanion := by
  refine TauCeti.isFiniteType_of_forall_connectedComponent (fun i j hij ↦ ?_) fun C ↦ ?_
  · by_cases heq : i = j
    · subst heq; simp [Matrix.cartanCompanion_apply_self] at hij
    · simp only [Matrix.cartanCompanion_apply_eq_zero_iff] at hij ⊢
      exact ⟨Ne.symm heq, h.apply_eq_zero_iff.mp hij.2⟩
  · have hinj : Function.Injective (Subtype.val : C.supp → K) := Subtype.val_injective
    have hsub := h.submatrix (Subtype.val : C.supp → K)
    rw [← Matrix.cartanCompanion_submatrix B hinj]
    have hconnC : hsub.diagram.graph.Connected := by
      rw [hsub.diagram_graph, Matrix.cartanCompanion_submatrix B hinj,
        diagramGraph_submatrix hinj B.cartanCompanion]
      exact C.connected_toSimpleGraph
    have hacycC : hsub.diagram.graph.IsAcyclic := by
      have hacyc0 : (diagramGraph B.cartanCompanion).IsAcyclic := by
        rw [← h.diagram_graph]
        exact hacyc
      rw [hsub.diagram_graph, Matrix.cartanCompanion_submatrix B hinj,
        diagramGraph_submatrix hinj B.cartanCompanion]
      exact hacyc0.of_comap ⟨Subtype.val, hinj⟩
    have htwoC : hsub.diagram.IsTwoFinite := by
      rw [h.diagram_submatrix]
      exact htwo.subdiagram hinj
    exact isFiniteType_cartanCompanion_of_isTree_of_isTwoFinite hsub ⟨hconnC, hacycC⟩ htwoC

/-- For a skew-symmetrizable integer matrix over a finite index type with an acyclic exchange
diagram, 2-finiteness is equivalent to the Cartan companion being of finite type. -/
theorem isTwoFinite_diagram_iff_isFiniteType_of_isAcyclic [Finite K]
    (h : B.IsSkewSymmetrizer s) (hacyc : h.diagram.graph.IsAcyclic) :
    h.diagram.IsTwoFinite ↔ TauCeti.IsFiniteType B.cartanCompanion :=
  ⟨fun htwo ↦ h.isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite hacyc htwo,
    fun hft ↦ h.isTwoFinite_diagram_of_isFiniteType hft⟩

end PublicAPI

end Matrix.IsSkewSymmetrizer

namespace TauCeti.ExchangeMatrix

variable {K : Type*} [DecidableEq K]

/-- If the exchange diagram of a finite square exchange matrix `B` is acyclic and 2-finite, then its
Cartan companion is of finite type. -/
theorem isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite [Finite K]
    (B : ExchangeMatrix (Function.Embedding.refl K))
    (hacyc : B.isSkewSymmetrizer.diagram.graph.IsAcyclic)
    (htwo : B.isSkewSymmetrizer.diagram.IsTwoFinite) :
    TauCeti.IsFiniteType B.matrix.cartanCompanion := by
  simpa [Function.Embedding.coe_refl, submatrix_id_id] using
    B.isSkewSymmetrizer.isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite hacyc htwo

/-- For a finite square exchange matrix with an acyclic exchange diagram, 2-finiteness of the
diagram is equivalent to the Cartan companion being of finite type. -/
theorem isTwoFinite_iff_isFiniteType_of_isAcyclic [Finite K]
    (B : ExchangeMatrix (Function.Embedding.refl K))
    (hacyc : B.isSkewSymmetrizer.diagram.graph.IsAcyclic) :
    B.isSkewSymmetrizer.diagram.IsTwoFinite ↔ TauCeti.IsFiniteType B.matrix.cartanCompanion := by
  simpa [Function.Embedding.coe_refl, submatrix_id_id] using
    B.isSkewSymmetrizer.isTwoFinite_diagram_iff_isFiniteType_of_isAcyclic hacyc

end TauCeti.ExchangeMatrix

/-! ### Checks -/

section Checks

private def checkG2Matrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -3, 0]

private theorem checkG2Skew : checkG2Matrix.IsSkewSymmetrizer ![3, 1] :=
  ⟨by decide, by decide⟩

example : TauCeti.IsFiniteType checkG2Matrix.cartanCompanion := by
  have hacyc : checkG2Skew.diagram.graph.IsAcyclic := by
    rw [checkG2Skew.diagram_graph]
    exact SimpleGraph.isAcyclic_of_forall_adj_le_eq id fun v u w _ _ huv hwv ↦ by
      fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all
  have htwo : checkG2Skew.diagram.IsTwoFinite := by
    rw [checkG2Skew.isTwoFinite_diagram_iff]
    intro w i j hij
    by_cases hij' : i = j
    · subst hij'; simp [(checkG2Skew.matrixMutationWord w).apply_self]
    · exact (forall_abs_matrixMutationWord_mul_le_iff_of_card_le_two
        (by simp) checkG2Matrix 3).mpr (fun a b _ ↦ by
          fin_cases a <;> fin_cases b <;> norm_num [checkG2Matrix]) w i j hij'
  exact checkG2Skew.isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite hacyc htwo

private def checkZero2Matrix : Matrix (Fin 2) (Fin 2) ℤ := 0

private theorem checkZero2Skew : checkZero2Matrix.IsSkewSymmetrizer ![1, 1] :=
  ⟨by decide, by decide⟩

example : TauCeti.IsFiniteType checkZero2Matrix.cartanCompanion := by
  have hacyc : checkZero2Skew.diagram.graph.IsAcyclic := by
    rw [checkZero2Skew.diagram_graph]
    exact SimpleGraph.isAcyclic_of_forall_adj_le_eq id fun v u w hvu _ _ _ ↦ by
      rw [← checkZero2Skew.diagram_graph] at hvu
      have hnz := (checkZero2Skew.diagram_graph_adj_iff.mp hvu).2
      exact (hnz rfl).elim
  have htwo : checkZero2Skew.diagram.IsTwoFinite := by
    rw [checkZero2Skew.isTwoFinite_diagram_iff]
    intro w i j hij
    induction w generalizing i j with
    | nil => simp [checkZero2Matrix]
    | cons k ws ih =>
      have h0 : matrixMutation (Function.Embedding.refl (Fin 2)) checkZero2Matrix k = 0 := by
        ext a b; simp [matrixMutation_apply, checkZero2Matrix]
      rw [matrixMutationWord_cons, h0]
      simpa [checkZero2Matrix] using ih i j hij
  exact checkZero2Skew.isFiniteType_cartanCompanion_of_isAcyclic_of_isTwoFinite hacyc htwo

end Checks
