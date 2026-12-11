/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.QuasiCartan.FiniteType
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.Orientation

import TauCeti.Algebra.Cluster.ExchangeMatrix.Diagram.AffineObstructions
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Data.Int.MulEqTwo
import TauCeti.LinearAlgebra.RootSystem.FiniteType.DoubleEdge.Classification
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Double-edge trees with 2-finite exchange diagrams

This file handles the double-edge branch of the Fomin--Zelevinsky classification for acyclic
2-finite exchange diagrams: any finite tree exchange diagram that is 2-finite, has no edge of
weight `3`, and has an edge of weight `2` has Cartan companion of finite type (`Bₙ`, `Cₙ`, or `F₄`).

The obstructions from `AffineObstructions` exclude having two weight-`2` edges
(`twoDoubleEdgePathWeight`) or branching outside a double edge (`forkedDoubleEdgeWeight`),
reducing the tree to a path graph, after which `affineF4Weight` excludes all non-finite-type
lengths.

## Main results

* `Matrix.IsSkewSymmetrizer.isFiniteType_cartanCompanion_of_isTree_of_exists_weight_eq_two`: a
  finite skew-symmetrizable integer matrix whose diagram is a 2-finite tree with no triple edge
  and at least one double edge has a finite-type Cartan companion.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Invent. Math. 154 (2003), 63–121, Lemma 7.8.
-/

public section

open Matrix TauCeti

namespace Matrix.IsSkewSymmetrizer

section Helpers

variable {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ}

/-- The diagram weight `h.diagram.weight i j` equals `B.cartanCompanion i j * B.cartanCompanion j i`
for distinct indices `i ≠ j`. -/
theorem diagram_weight_eq_cartanCompanion_mul [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) {i j : K} (hij : i ≠ j) :
    h.diagram.weight i j = ((B.cartanCompanion i j * B.cartanCompanion j i : ℤ) : ℝ) := by
  rw [h.diagram_weight]
  exact_mod_cast (B.cartanCompanion_apply_mul_apply_of_ne hij).symm

/-- In a 2-finite exchange diagram of a skew-symmetrizable integer matrix, every adjacent pair has
weight `1`, `2`, or `3`. -/
theorem diagram_weight_mem_of_adj_of_isTwoFinite [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (htwo : h.diagram.IsTwoFinite) {i j : K} (hadj : h.diagram.graph.Adj i j) :
    h.diagram.weight i j = 1 ∨ h.diagram.weight i j = 2 ∨ h.diagram.weight i j = 3 := by
  have hij : i ≠ j := h.diagram.graph.ne_of_adj hadj
  have hle : |B i j * B j i| ≤ 3 := by
    simpa [matrixMutationWord_nil] using (h.isTwoFinite_diagram_iff.mp htwo) [] i j hij
  have hpos : 0 < |B i j * B j i| := by
    have h0 : 0 < h.diagram.weight i j := (h.diagram.graph_adj_iff_weight_pos i j).mp hadj
    rw [h.diagram_weight] at h0
    exact_mod_cast h0
  have hcases : |B i j * B j i| = 1 ∨ |B i j * B j i| = 2 ∨ |B i j * B j i| = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · left; rw [h.diagram_weight]; exact_mod_cast h1
  · right; left; rw [h.diagram_weight]; exact_mod_cast h2
  · right; right; rw [h.diagram_weight]; exact_mod_cast h3

/-- If two distinct vertices have diagram weight `1`, the off-diagonal Cartan companion entry
equals `-1`. -/
theorem cartanCompanion_eq_neg_one_of_diagram_weight_eq_one [DecidableEq K]
    (h : B.IsSkewSymmetrizer s) {i j : K} (hij : i ≠ j) (hw : h.diagram.weight i j = 1) :
    B.cartanCompanion i j = -1 := by
  rw [h.diagram_weight] at hw
  have habs : |B i j| * |B j i| = 1 := by
    have hz : |B i j * B j i| = 1 := by exact_mod_cast hw
    rwa [abs_mul] at hz
  have h1 : |B i j| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp habs with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact ha
    · have := abs_nonneg (B i j); omega
  rw [B.cartanCompanion_apply_of_ne hij, h1]

private theorem diagram_weight_eq_zero_of_not_adj (h : B.IsSkewSymmetrizer s) {i j : K}
    (hnot : ¬h.diagram.graph.Adj i j) : h.diagram.weight i j = 0 :=
  (h.diagram.weight_eq_zero_iff i j).mpr (not_ne_iff.mp ((h.diagram.graph_adj i j).not.mp hnot))

private theorem isAcyclic_not_adj_third {G : SimpleGraph K} (hacyc : G.IsAcyclic)
    {a b c : K} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬G.Adj a c := by
  intro hac
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hac.symm .nil))
  exact hacyc p (by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    exact ⟨by simp [SimpleGraph.Walk.isPath_def, hab.ne.symm, hbc.ne, hac.ne.symm],
      by simp [hab.ne, hbc.ne, hac.ne]⟩)

private theorem subdiagram_weight_eq_of_lt {m : ℕ} {Γ : ExchangeDiagram K}
    {w : Fin m → Fin m → ℝ} (hwsymm : ∀ i j, w j i = w i j) (hwdiag : ∀ i, w i i = 0)
    (f : Fin m → K) (hlt : ∀ i j : Fin m, i.val < j.val → Γ.weight (f i) (f j) = w i j) :
    ∀ i j : Fin m, (Γ.subdiagram f).weight i j = w i j := by
  intro i j
  rw [ExchangeDiagram.subdiagram_weight]
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact hlt i j hij
  · have : i = j := Fin.ext hij
    subst this
    rw [ExchangeDiagram.weight_self, hwdiag]
  · rw [ExchangeDiagram.weight_symm, hwsymm, hlt j i hji]

private theorem ne_of_path_length_pos {G : SimpleGraph K} {u v : K} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : 0 < p.length) : u ≠ v := by
  rintro rfl
  have h0 := hp.getVert_injOn (Set.mem_Iic.mpr (Nat.zero_le p.length))
    (Set.mem_Iic.mpr le_rfl) (by simp)
  omega

private theorem getVert_ne_start_of_path {G : SimpleGraph K} {u v : K} {p : G.Walk u v}
    (hp : p.IsPath) {i : ℕ} (hi0 : 0 < i) (hi : i ≤ p.length) : p.getVert i ≠ u := by
  intro hEq
  have h0 := hp.getVert_injOn (Set.mem_Iic.mpr hi)
    (Set.mem_Iic.mpr (Nat.zero_le p.length)) (hEq.trans p.getVert_zero.symm)
  omega

private theorem start_notMem_support_dropUntil {G : SimpleGraph K} [DecidableEq K]
    {u a v : K} {p : G.Walk u a} (hp : p.IsPath) (hv : v ∈ p.support) (huv : u ≠ v) :
    u ∉ (p.dropUntil v hv).support := by
  intro hmem
  obtain ⟨k, hkEq, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    exact huv (hkEq.symm.trans (SimpleGraph.Walk.getVert_zero _))
  have hlen_eq : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
    have := congrArg SimpleGraph.Walk.length (p.take_spec hv)
    rwa [SimpleGraph.Walk.length_append] at this
  have hget : p.getVert ((p.takeUntil v hv).length + k) = p.getVert 0 := by
    have hnotlt : ¬((p.takeUntil v hv).length + k < (p.takeUntil v hv).length) := by omega
    have h1 : p.getVert ((p.takeUntil v hv).length + k) =
        ((p.takeUntil v hv).append (p.dropUntil v hv)).getVert ((p.takeUntil v hv).length + k) := by
      rw [p.take_spec hv]
    rw [h1, SimpleGraph.Walk.getVert_append, ite_eq_right hnotlt, Nat.add_sub_cancel_left]
    exact hkEq.trans p.getVert_zero.symm
  have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega))
    (Set.mem_Iic.mpr (Nat.zero_le p.length)) hget
  omega

private theorem end_notMem_support_takeUntil {G : SimpleGraph K} [DecidableEq K]
    {u a b : K} {p : G.Walk u a} (hp : p.IsPath) (hb : b ∈ p.support) (hba : b ≠ a) :
    a ∉ (p.takeUntil b hb).support := by
  intro hmem
  obtain ⟨k, hkEq, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
  have hrpos : 0 < (p.dropUntil b hb).length := by
    by_contra hr0
    exact hba (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos hr0))
  have hlen_eq : (p.takeUntil b hb).length + (p.dropUntil b hb).length = p.length := by
    have := congrArg SimpleGraph.Walk.length (p.take_spec hb)
    rwa [SimpleGraph.Walk.length_append] at this
  have hget : p.getVert k = p.getVert p.length := by
    have h1 : p.getVert k = ((p.takeUntil b hb).append (p.dropUntil b hb)).getVert k := by
      rw [p.take_spec hb]
    rw [h1, SimpleGraph.Walk.getVert_append]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact False.elim (hba (hkEq.symm.trans (SimpleGraph.Walk.getVert_length _)).symm)
    · rw [ite_eq_left hlt, hkEq, p.getVert_length]
  have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) hget
  omega

end Helpers

section DoubleEdge

variable {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ}

private theorem weight_eq_one_or_two_of_adj [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (htwo : h.diagram.IsTwoFinite) (hno3 : ∀ a b, h.diagram.weight a b ≠ 3)
    {i j : K} (hadj : h.diagram.graph.Adj i j) :
    h.diagram.weight i j = 1 ∨ h.diagram.weight i j = 2 := by
  rcases h.diagram_weight_mem_of_adj_of_isTwoFinite htwo hadj with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd h3 (hno3 i j)

private def twoDoubleEdgePathMap {G : SimpleGraph K} {x₁ x₂ : K} (p : G.Walk x₁ x₂)
    (y₁ y₂ : K) (i : Fin (p.length + 3)) : K :=
  if i.val = 0 then y₁ else if i.val = p.length + 2 then y₂ else p.getVert (i.val - 1)

private lemma twoDoubleEdgePathMap_zero {G : SimpleGraph K} {x₁ x₂ : K} (p : G.Walk x₁ x₂)
    (y₁ y₂ : K) {i : Fin (p.length + 3)} (hi : i.val = 0) :
    twoDoubleEdgePathMap p y₁ y₂ i = y₁ := by
  simp [twoDoubleEdgePathMap, hi]

private lemma twoDoubleEdgePathMap_end {G : SimpleGraph K} {x₁ x₂ : K} (p : G.Walk x₁ x₂)
    (y₁ y₂ : K) {i : Fin (p.length + 3)} (hi : i.val = p.length + 2) :
    twoDoubleEdgePathMap p y₁ y₂ i = y₂ := by
  simp [twoDoubleEdgePathMap, hi]

private lemma twoDoubleEdgePathMap_mid {G : SimpleGraph K} {x₁ x₂ : K} (p : G.Walk x₁ x₂)
    (y₁ y₂ : K) {i : Fin (p.length + 3)} (hi0 : i.val ≠ 0) (hiend : i.val ≠ p.length + 2) :
    twoDoubleEdgePathMap p y₁ y₂ i = p.getVert (i.val - 1) := by
  simp [twoDoubleEdgePathMap, hi0, hiend]

private theorem twoDoubleEdgePathMap_injective {G : SimpleGraph K}
    {x₁ x₂ y₁ y₂ : K} {p : G.Walk x₁ x₂} (hp : p.IsPath)
    (hy₁_off : y₁ ∉ p.support) (hy₂_off : y₂ ∉ p.support) (hy₁₂ : y₁ ≠ y₂) :
    Function.Injective (twoDoubleEdgePathMap p y₁ y₂) := by
  intro i j hij
  rcases eq_or_ne i.val 0 with hi0 | hi0 <;> rcases eq_or_ne j.val 0 with hj0 | hj0
  · exact Fin.ext (hi0.trans hj0.symm)
  · rw [twoDoubleEdgePathMap_zero p y₁ y₂ hi0] at hij
    rcases eq_or_ne j.val (p.length + 2) with hjend | hjend
    · rw [twoDoubleEdgePathMap_end p y₁ y₂ hjend] at hij; exact absurd hij hy₁₂
    · rw [twoDoubleEdgePathMap_mid p y₁ y₂ hj0 hjend] at hij
      exact absurd (hij ▸ p.getVert_mem_support _) hy₁_off
  · rw [twoDoubleEdgePathMap_zero p y₁ y₂ hj0] at hij
    rcases eq_or_ne i.val (p.length + 2) with hiend | hiend
    · rw [twoDoubleEdgePathMap_end p y₁ y₂ hiend] at hij; exact absurd hij.symm hy₁₂
    · rw [twoDoubleEdgePathMap_mid p y₁ y₂ hi0 hiend] at hij
      exact absurd (hij.symm ▸ p.getVert_mem_support _) hy₁_off
  · rcases eq_or_ne i.val (p.length + 2) with hiend | hiend <;>
      rcases eq_or_ne j.val (p.length + 2) with hjend | hjend
    · exact Fin.ext (hiend.trans hjend.symm)
    · rw [twoDoubleEdgePathMap_end p y₁ y₂ hiend,
        twoDoubleEdgePathMap_mid p y₁ y₂ hj0 hjend] at hij
      exact absurd (hij ▸ p.getVert_mem_support _) hy₂_off
    · rw [twoDoubleEdgePathMap_mid p y₁ y₂ hi0 hiend,
        twoDoubleEdgePathMap_end p y₁ y₂ hjend] at hij
      exact absurd (hij.symm ▸ p.getVert_mem_support _) hy₂_off
    · rw [twoDoubleEdgePathMap_mid p y₁ y₂ hi0 hiend,
        twoDoubleEdgePathMap_mid p y₁ y₂ hj0 hjend] at hij
      have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hij
      exact Fin.ext (by omega)

private theorem twoDoubleEdgePathMap_weight_lt_zero (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {x₁ x₂ y₁ y₂ : K} {p : h.diagram.graph.Walk x₁ x₂}
    (hp : p.IsPath) (hy₁ : h.diagram.graph.Adj y₁ x₁) (hy₁_off : y₁ ∉ p.support)
    (hw₁ : h.diagram.weight y₁ x₁ = 2) (hy₂ : h.diagram.graph.Adj x₂ y₂)
    (hy₂_off : y₂ ∉ p.support) {i j : Fin (p.length + 3)} (hij : i.val < j.val)
    (hi0 : i.val = 0) :
    h.diagram.weight (twoDoubleEdgePathMap p y₁ y₂ i) (twoDoubleEdgePathMap p y₁ y₂ j) =
      ExchangeDiagram.twoDoubleEdgePathWeight p.length i j := by
  have h1_ne : y₁ ≠ p.snd := fun heq ↦ hy₁_off (heq ▸ p.getVert_mem_support 1)
  rw [twoDoubleEdgePathMap_zero p y₁ y₂ hi0,
    ExchangeDiagram.twoDoubleEdgePathWeight_of_lt p.length hij]
  rcases eq_or_ne j.val (p.length + 2) with hjend | hjend
  · have hnot : ¬h.diagram.graph.Adj y₁ y₂ := by
      rcases Nat.eq_zero_or_pos p.length with hp0 | _
      · have := SimpleGraph.Walk.eq_of_length_eq_zero hp0
        subst this; exact isAcyclic_not_adj_third hacyc hy₁ hy₂
      · exact hacyc.not_adj_of_adj_start_of_adj_end hy₁.symm hy₁_off hy₂ hy₂_off
    rw [twoDoubleEdgePathMap_end p y₁ y₂ hjend, h.diagram_weight_eq_zero_of_not_adj hnot]
    split_ifs <;> first | (exfalso; omega) | rfl
  · rw [twoDoubleEdgePathMap_mid p y₁ y₂ (by omega) hjend]
    have hadj := hacyc.adj_getVert_iff_eq_zero hp hy₁.symm h1_ne (j := j.val - 1) (by omega)
    by_cases hj1 : j.val = 1
    · have hjv : p.getVert (j.val - 1) = x₁ := by simp [hj1]
      rw [hjv, hw₁]; split_ifs <;> first | (exfalso; omega) | rfl
    · rw [h.diagram_weight_eq_zero_of_not_adj (mt hadj.mp (by omega))]
      split_ifs <;> first | (exfalso; omega) | rfl

private theorem twoDoubleEdgePathMap_weight_lt (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {x₁ x₂ y₁ y₂ : K} {p : h.diagram.graph.Walk x₁ x₂}
    (hp : p.IsPath) (hy₁ : h.diagram.graph.Adj y₁ x₁) (hy₁_off : y₁ ∉ p.support)
    (hw₁ : h.diagram.weight y₁ x₁ = 2) (hy₂ : h.diagram.graph.Adj x₂ y₂)
    (hy₂_off : y₂ ∉ p.support) (hw₂ : h.diagram.weight x₂ y₂ = 2)
    (hall : ∀ k < p.length, h.diagram.weight (p.getVert k) (p.getVert (k + 1)) = 1)
    {i j : Fin (p.length + 3)} (hij : i.val < j.val) :
    h.diagram.weight (twoDoubleEdgePathMap p y₁ y₂ i) (twoDoubleEdgePathMap p y₁ y₂ j) =
      ExchangeDiagram.twoDoubleEdgePathWeight p.length i j := by
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · exact twoDoubleEdgePathMap_weight_lt_zero h hacyc hp hy₁ hy₁_off hw₁ hy₂ hy₂_off hij hi0
  · have h2_ne : y₂ ≠ p.penultimate :=
      fun heq ↦ hy₂_off (heq ▸ p.getVert_mem_support (p.length - 1))
    have hiend : i.val ≠ p.length + 2 := by omega
    rw [twoDoubleEdgePathMap_mid p y₁ y₂ hi0 hiend,
      ExchangeDiagram.twoDoubleEdgePathWeight_of_lt p.length hij]
    rcases eq_or_ne j.val (p.length + 2) with hjend | hjend
    · rw [twoDoubleEdgePathMap_end p y₁ y₂ hjend]
      have hadj := hacyc.adj_getVert_iff_eq_length hp hy₂ h2_ne (j := i.val - 1) (by omega)
      by_cases hilast : i.val = p.length + 1
      · have hiv : p.getVert (i.val - 1) = x₂ := by
          rw [show i.val - 1 = p.length by omega, p.getVert_length]
        rw [hiv, hw₂]; split_ifs <;> first | (exfalso; omega) | rfl
      · have hno : ¬h.diagram.graph.Adj (p.getVert (i.val - 1)) y₂ :=
          fun h' ↦ hilast (by have := hadj.mp h'.symm; omega)
        rw [h.diagram_weight_eq_zero_of_not_adj hno]
        split_ifs <;> first | (exfalso; omega) | rfl
    · rw [twoDoubleEdgePathMap_mid p y₁ y₂ (by omega) hjend]
      have hadj := hacyc.adj_getVert_iff_succ hp (i := i.val - 1) (j := j.val - 1)
        (by omega) (by omega)
      by_cases hsucc : j.val = i.val + 1
      · have hsucc' : i.val - 1 + 1 = j.val - 1 := by omega
        rw [← hsucc', hall (i.val - 1) (by omega)]
        split_ifs <;> first | (exfalso; omega) | rfl
      · have hno : ¬h.diagram.graph.Adj (p.getVert (i.val - 1)) (p.getVert (j.val - 1)) :=
          fun h' ↦ hsucc (by rcases hadj.mp h' with hc | hc <;> omega)
        rw [h.diagram_weight_eq_zero_of_not_adj hno]
        rw [ite_eq_right hsucc]

private theorem not_twoDoubleEdgePath_of_all_one [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) (htwo : h.diagram.IsTwoFinite)
    {x₁ x₂ y₁ y₂ : K} {p : h.diagram.graph.Walk x₁ x₂} (hp : p.IsPath)
    (hy₁ : h.diagram.graph.Adj y₁ x₁) (hy₁_off : y₁ ∉ p.support)
    (hw₁ : h.diagram.weight y₁ x₁ = 2) (hy₂ : h.diagram.graph.Adj x₂ y₂)
    (hy₂_off : y₂ ∉ p.support) (hw₂ : h.diagram.weight x₂ y₂ = 2)
    (hne : s(y₁, x₁) ≠ s(x₂, y₂))
    (hall : ∀ k < p.length, h.diagram.weight (p.getVert k) (p.getVert (k + 1)) = 1) :
    False := by
  have hy₁₂ : y₁ ≠ y₂ := by
    rintro rfl
    rcases Nat.eq_zero_or_pos p.length with hp0 | hpos
    · have := SimpleGraph.Walk.eq_of_length_eq_zero hp0
      subst this; exact hne Sym2.eq_swap
    · exact hacyc.ne_of_adj_start_of_adj_end (ne_of_path_length_pos hp hpos)
        hy₁.symm hy₁_off hy₂ rfl
  have hinj := twoDoubleEdgePathMap_injective hp hy₁_off hy₂_off hy₁₂
  refine ExchangeDiagram.not_isTwoFinite_twoDoubleEdgePath p.length
    (Γ := h.diagram.subdiagram (twoDoubleEdgePathMap p y₁ y₂))
    (subdiagram_weight_eq_of_lt (ExchangeDiagram.twoDoubleEdgePathWeight_symm p.length)
      (ExchangeDiagram.twoDoubleEdgePathWeight_self p.length) _ fun i j hij ↦
        twoDoubleEdgePathMap_weight_lt h hacyc hp hy₁ hy₁_off hw₁ hy₂ hy₂_off hw₂ hall hij)
    ?_ (htwo.subdiagram hinj)
  rw [ExchangeDiagram.subdiagram_graph]
  exact hacyc.of_comap ⟨_, hinj⟩

private theorem not_walk_two_double_edges_len [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) (htwo : h.diagram.IsTwoFinite)
    (hno3 : ∀ a b, h.diagram.weight a b ≠ 3) :
    ∀ (m : ℕ) {x₁ x₂ y₁ y₂ : K} {p : h.diagram.graph.Walk x₁ x₂},
      p.length = m → p.IsPath →
      h.diagram.graph.Adj y₁ x₁ → y₁ ∉ p.support → h.diagram.weight y₁ x₁ = 2 →
      h.diagram.graph.Adj x₂ y₂ → y₂ ∉ p.support → h.diagram.weight x₂ y₂ = 2 →
      s(y₁, x₁) ≠ s(x₂, y₂) → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x₁ x₂ y₁ y₂ p hm hp hy₁ hy₁_off hw₁ hy₂ hy₂_off hw₂ hne
    by_cases hall : ∀ k < p.length, h.diagram.weight (p.getVert k) (p.getVert (k + 1)) = 1
    · exact not_twoDoubleEdgePath_of_all_one h hacyc htwo hp hy₁ hy₁_off hw₁
        hy₂ hy₂_off hw₂ hne hall
    · push Not at hall
      obtain ⟨k, hk, hwk⟩ := hall
      have hadj_k : h.diagram.graph.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk
      have hw2 : h.diagram.weight (p.getVert k) (p.getVert (k + 1)) = 2 :=
        (h.weight_eq_one_or_two_of_adj htwo hno3 hadj_k).resolve_left hwk
      let q := p.drop (k + 1)
      have hqlen : q.length < m := by
        dsimp [q]; rw [SimpleGraph.Walk.drop_length]; omega
      have hy₁'_off : p.getVert k ∉ q.support := fun hmem ↦ by
        obtain ⟨j, hjEq, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
        have hj' : p.getVert (k + 1 + j) = p.getVert k := by
          simpa [q] using hjEq
        have hjlen : j ≤ p.length - (k + 1) := by
          simpa [q, SimpleGraph.Walk.drop_length] using hj
        have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega)) hj'
        omega
      have hy₂'_off : y₂ ∉ q.support :=
        fun hmem ↦ hy₂_off ((p.isSubwalk_drop (k + 1)).support_subset hmem)
      have hne' : s(p.getVert k, p.getVert (k + 1)) ≠ s(x₂, y₂) := fun heq ↦ by
        have hy2_mem : y₂ ∈ s(p.getVert k, p.getVert (k + 1)) := by rw [heq]; simp
        simp only [Sym2.mem_iff] at hy2_mem
        rcases hy2_mem with rfl | rfl <;> exact hy₂_off (p.getVert_mem_support _)
      exact ih q.length hqlen rfl (hp.drop (k + 1)) hadj_k hy₁'_off hw2 hy₂ hy₂'_off hw₂ hne'

private theorem eq_sym2_of_weight_eq_two [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hno3 : ∀ a b, h.diagram.weight a b ≠ 3) {u v a b : K}
    (huv : h.diagram.weight u v = 2) (hab : h.diagram.weight a b = 2) :
    s(u, v) = s(a, b) := by
  by_contra hne
  have hadj_uv : h.diagram.graph.Adj u v :=
    (h.diagram.graph_adj_iff_weight_pos u v).mpr (by rw [huv]; norm_num)
  have hadj_ab : h.diagram.graph.Adj a b :=
    (h.diagram.graph_adj_iff_weight_pos a b).mpr (by rw [hab]; norm_num)
  obtain ⟨p₀, hp₀⟩ := (htree.connected.preconnected u a).exists_isPath
  obtain ⟨x₁, y₁, p₁, hp₁, hy₁, hy₁_off, hw₁, hs₁⟩ :
      ∃ x₁ y₁, ∃ p₁ : h.diagram.graph.Walk x₁ a, p₁.IsPath ∧ h.diagram.graph.Adj y₁ x₁ ∧
        y₁ ∉ p₁.support ∧ h.diagram.weight y₁ x₁ = 2 ∧ s(y₁, x₁) = s(u, v) := by
    by_cases hv : v ∈ p₀.support
    · exact ⟨v, u, p₀.dropUntil v hv, hp₀.dropUntil hv, hadj_uv,
        start_notMem_support_dropUntil hp₀ hv hadj_uv.ne, huv, rfl⟩
    · exact ⟨u, v, p₀, hp₀, hadj_uv.symm, hv,
        (ExchangeDiagram.weight_symm _ u v).trans huv, Sym2.eq_swap⟩
  obtain ⟨x₂, y₂, p₂, hp₂, hy₂, hy₂_off, hy₁_off₂, hw₂, hs₂⟩ :
      ∃ x₂ y₂, ∃ p₂ : h.diagram.graph.Walk x₁ x₂, p₂.IsPath ∧ h.diagram.graph.Adj x₂ y₂ ∧
        y₂ ∉ p₂.support ∧ y₁ ∉ p₂.support ∧ h.diagram.weight x₂ y₂ = 2 ∧
        s(x₂, y₂) = s(a, b) := by
    by_cases hb : b ∈ p₁.support
    · exact ⟨b, a, p₁.takeUntil b hb, hp₁.takeUntil hb, hadj_ab.symm,
        end_notMem_support_takeUntil hp₁ hb hadj_ab.ne.symm,
        fun hm ↦ hy₁_off (p₁.support_takeUntil_subset_support hb hm),
        (ExchangeDiagram.weight_symm _ a b).trans hab, Sym2.eq_swap⟩
    · exact ⟨a, b, p₁, hp₁, hadj_ab, hb, hy₁_off, hab, rfl⟩
  exact not_walk_two_double_edges_len h htree.isAcyclic htwo hno3 p₂.length rfl hp₂
    hy₁ hy₁_off₂ hw₁ hy₂ hy₂_off hw₂ (by rw [hs₁, hs₂]; exact hne)

private def forkedDoubleEdgeMap {G : SimpleGraph K} {c near : K} (p : G.Walk c near)
    (d : Fin 2 → K) (far : K) (i : Fin (p.length + 4)) : K :=
  if i.val = 0 then c
  else if i.val = 1 then d 0
  else if i.val = 2 then d 1
  else if i.val = p.length + 3 then far
  else p.getVert (i.val - 2)

private lemma forkedDoubleEdgeMap_zero {G : SimpleGraph K} {c near : K} (p : G.Walk c near)
    (d : Fin 2 → K) (far : K) {i : Fin (p.length + 4)} (hi : i.val = 0) :
    forkedDoubleEdgeMap p d far i = c := by
  simp [forkedDoubleEdgeMap, hi]

private lemma forkedDoubleEdgeMap_one {G : SimpleGraph K} {c near : K} (p : G.Walk c near)
    (d : Fin 2 → K) (far : K) {i : Fin (p.length + 4)} (hi : i.val = 1) :
    forkedDoubleEdgeMap p d far i = d 0 := by
  simp [forkedDoubleEdgeMap, hi]

private lemma forkedDoubleEdgeMap_two {G : SimpleGraph K} {c near : K} (p : G.Walk c near)
    (d : Fin 2 → K) (far : K) {i : Fin (p.length + 4)} (hi : i.val = 2) :
    forkedDoubleEdgeMap p d far i = d 1 := by
  simp [forkedDoubleEdgeMap, hi]

private lemma forkedDoubleEdgeMap_end {G : SimpleGraph K} {c near : K} (p : G.Walk c near)
    (d : Fin 2 → K) (far : K) {i : Fin (p.length + 4)} (hi : i.val = p.length + 3) :
    forkedDoubleEdgeMap p d far i = far := by
  simp [forkedDoubleEdgeMap, hi]

private lemma forkedDoubleEdgeMap_mid {G : SimpleGraph K} {c near : K} (p : G.Walk c near)
    (d : Fin 2 → K) (far : K) {i : Fin (p.length + 4)} (hi3 : 3 ≤ i.val)
    (hiend : i.val ≠ p.length + 3) :
    forkedDoubleEdgeMap p d far i = p.getVert (i.val - 2) := by
  dsimp [forkedDoubleEdgeMap]
  split_ifs <;> first | (exfalso; omega) | rfl

private theorem forkedDoubleEdgeMap_lt_three_ne_ge_three {G : SimpleGraph K} {c near far : K}
    {d : Fin 2 → K} {p : G.Walk c near} (hp : p.IsPath)
    (hd_off : ∀ r, d r ∉ p.support) (hd_far : ∀ r, d r ≠ far) (hfar_off : far ∉ p.support)
    {i j : Fin (p.length + 4)} (hi : i.val < 3) (hj : 3 ≤ j.val) :
    forkedDoubleEdgeMap p d far i ≠ forkedDoubleEdgeMap p d far j := by
  intro hij
  have hi012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases eq_or_ne j.val (p.length + 3) with hjend | hjend
  · rw [forkedDoubleEdgeMap_end p d far hjend] at hij
    rcases hi012 with hi0 | hi1 | hi2
    · rw [forkedDoubleEdgeMap_zero p d far hi0] at hij
      exact hfar_off (hij ▸ p.start_mem_support)
    · rw [forkedDoubleEdgeMap_one p d far hi1] at hij; exact hd_far 0 hij
    · rw [forkedDoubleEdgeMap_two p d far hi2] at hij; exact hd_far 1 hij
  · rw [forkedDoubleEdgeMap_mid p d far hj hjend] at hij
    rcases hi012 with hi0 | hi1 | hi2
    · rw [forkedDoubleEdgeMap_zero p d far hi0] at hij
      exact getVert_ne_start_of_path hp (by omega) (by omega) hij.symm
    · rw [forkedDoubleEdgeMap_one p d far hi1] at hij
      exact hd_off 0 (hij ▸ p.getVert_mem_support _)
    · rw [forkedDoubleEdgeMap_two p d far hi2] at hij
      exact hd_off 1 (hij ▸ p.getVert_mem_support _)

private theorem forkedDoubleEdgeMap_injective {G : SimpleGraph K} {c near far : K}
    {d : Fin 2 → K} {p : G.Walk c near} (hp : p.IsPath)
    (hd_inj : Function.Injective d) (hd_off : ∀ r, d r ∉ p.support)
    (hd_far : ∀ r, d r ≠ far) (hfar_off : far ∉ p.support) :
    Function.Injective (forkedDoubleEdgeMap p d far) := by
  intro i j hij
  rcases lt_or_ge i.val 3 with hi3 | hi3 <;> rcases lt_or_ge j.val 3 with hj3 | hj3
  · have hi012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    have hj012 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hi012 with hi0 | hi1 | hi2 <;> rcases hj012 with hj0 | hj1 | hj2
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [forkedDoubleEdgeMap_zero _ _ _ hi0, forkedDoubleEdgeMap_one _ _ _ hj1] at hij
      exact (hd_off 0 (hij ▸ p.start_mem_support)).elim
    · rw [forkedDoubleEdgeMap_zero _ _ _ hi0, forkedDoubleEdgeMap_two _ _ _ hj2] at hij
      exact (hd_off 1 (hij ▸ p.start_mem_support)).elim
    · rw [forkedDoubleEdgeMap_one _ _ _ hi1, forkedDoubleEdgeMap_zero _ _ _ hj0] at hij
      exact (hd_off 0 (hij.symm ▸ p.start_mem_support)).elim
    · exact Fin.ext (hi1.trans hj1.symm)
    · rw [forkedDoubleEdgeMap_one _ _ _ hi1, forkedDoubleEdgeMap_two _ _ _ hj2] at hij
      exact absurd (hd_inj hij) (by decide)
    · rw [forkedDoubleEdgeMap_two _ _ _ hi2, forkedDoubleEdgeMap_zero _ _ _ hj0] at hij
      exact (hd_off 1 (hij.symm ▸ p.start_mem_support)).elim
    · rw [forkedDoubleEdgeMap_two _ _ _ hi2, forkedDoubleEdgeMap_one _ _ _ hj1] at hij
      exact absurd (hd_inj hij.symm) (by decide)
    · exact Fin.ext (hi2.trans hj2.symm)
  · exact absurd hij (forkedDoubleEdgeMap_lt_three_ne_ge_three hp hd_off hd_far hfar_off hi3 hj3)
  · exact absurd hij.symm
      (forkedDoubleEdgeMap_lt_three_ne_ge_three hp hd_off hd_far hfar_off hj3 hi3)
  · rcases eq_or_ne i.val (p.length + 3) with hiend | hiend <;>
      rcases eq_or_ne j.val (p.length + 3) with hjend | hjend
    · exact Fin.ext (hiend.trans hjend.symm)
    · rw [forkedDoubleEdgeMap_end _ _ _ hiend, forkedDoubleEdgeMap_mid _ _ _ hj3 hjend] at hij
      exact (hfar_off (hij ▸ p.getVert_mem_support _)).elim
    · rw [forkedDoubleEdgeMap_mid _ _ _ hi3 hiend, forkedDoubleEdgeMap_end _ _ _ hjend] at hij
      exact (hfar_off (hij.symm ▸ p.getVert_mem_support _)).elim
    · rw [forkedDoubleEdgeMap_mid _ _ _ hi3 hiend, forkedDoubleEdgeMap_mid _ _ _ hj3 hjend] at hij
      have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hij
      exact Fin.ext (by omega)

private theorem forkedDoubleEdgeMap_weight_lt_zero (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {c near far : K} {d : Fin 2 → K}
    {p : h.diagram.graph.Walk c near} (hp : p.IsPath)
    (hfar_adj : h.diagram.graph.Adj near far) (hfar_off : far ∉ p.support)
    (hw_far : h.diagram.weight near far = 2) (hd_w : ∀ r, h.diagram.weight c (d r) = 1)
    (hp_w : ∀ k < p.length, h.diagram.weight (p.getVert k) (p.getVert (k + 1)) = 1)
    {i j : Fin (p.length + 4)} (hij : i.val < j.val) (hi0 : i.val = 0) :
    h.diagram.weight (forkedDoubleEdgeMap p d far i) (forkedDoubleEdgeMap p d far j) =
      ExchangeDiagram.forkedDoubleEdgeWeight p.length i j := by
  have hfar_ne_pen : far ≠ p.penultimate :=
    fun heq ↦ hfar_off (heq ▸ p.getVert_mem_support (p.length - 1))
  rw [forkedDoubleEdgeMap_zero p d far hi0,
    ExchangeDiagram.forkedDoubleEdgeWeight_of_lt p.length hij]
  rcases lt_trichotomy j.val 3 with hj3 | hj3 | hj3
  · have : j.val = 1 ∨ j.val = 2 := by omega
    rcases this with hj1 | hj2
    · rw [forkedDoubleEdgeMap_one p d far hj1, hd_w 0]; split_ifs <;> first | (exfalso; omega) | rfl
    · rw [forkedDoubleEdgeMap_two p d far hj2, hd_w 1]; split_ifs <;> first | (exfalso; omega) | rfl
  · rcases Nat.eq_zero_or_pos p.length with hp0 | hpos
    · have hcn : near = c := (SimpleGraph.Walk.eq_of_length_eq_zero hp0).symm
      have hw_c : h.diagram.weight c far = 2 := hcn ▸ hw_far
      rw [forkedDoubleEdgeMap_end p d far (by omega), hw_c]
      split_ifs <;> first | (exfalso; omega) | rfl
    · have hj' : j.val - 2 = 0 + 1 := by omega
      have hw0 : h.diagram.weight c (p.getVert (0 + 1)) = 1 := by
        simpa [p.getVert_zero] using hp_w 0 hpos
      rw [forkedDoubleEdgeMap_mid p d far (by omega) (by omega), hj', hw0]
      split_ifs <;> first | (exfalso; omega) | rfl
  · rcases eq_or_ne j.val (p.length + 3) with hjend | hjend
    · rw [forkedDoubleEdgeMap_end p d far hjend]
      have hno : ¬h.diagram.graph.Adj c far := fun hc ↦ by
        have hc' : h.diagram.graph.Adj (p.getVert 0) far := by simpa [p.getVert_zero] using hc
        exact (by omega : 0 ≠ p.length) ((hacyc.adj_getVert_iff_eq_length hp hfar_adj
          hfar_ne_pen (j := 0) (Nat.zero_le _)).mp hc'.symm)
      rw [h.diagram_weight_eq_zero_of_not_adj hno]
      split_ifs <;> first | (exfalso; omega) | rfl
    · rw [forkedDoubleEdgeMap_mid p d far (by omega) hjend]
      have hadj := hacyc.adj_getVert_iff_succ hp (i := 0) (j := j.val - 2)
        (Nat.zero_le _) (by omega)
      have hno : ¬h.diagram.graph.Adj c (p.getVert (j.val - 2)) := fun hc ↦ by
        have hc' : h.diagram.graph.Adj (p.getVert 0) (p.getVert (j.val - 2)) := by
          simpa [p.getVert_zero] using hc
        exact (by omega : ¬(0 + 1 = j.val - 2 ∨ j.val - 2 + 1 = 0)) (hadj.mp hc')
      rw [h.diagram_weight_eq_zero_of_not_adj hno]
      split_ifs <;> first | (exfalso; omega) | rfl

private theorem forkedDoubleEdgeMap_weight_lt_one_two (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {c near far : K} {d : Fin 2 → K}
    {p : h.diagram.graph.Walk c near} (hp : p.IsPath)
    (hd_adj : ∀ r, h.diagram.graph.Adj c (d r)) (hd_off : ∀ r, d r ∉ p.support)
    (hfar_adj : h.diagram.graph.Adj near far) (hfar_off : far ∉ p.support)
    {i j : Fin (p.length + 4)} (hij : i.val < j.val) (hi12 : i.val = 1 ∨ i.val = 2) :
    h.diagram.weight (forkedDoubleEdgeMap p d far i) (forkedDoubleEdgeMap p d far j) =
      ExchangeDiagram.forkedDoubleEdgeWeight p.length i j := by
  have hd_ne_snd (r : Fin 2) : d r ≠ p.snd := fun heq ↦ hd_off r (heq ▸ p.getVert_mem_support 1)
  rw [ExchangeDiagram.forkedDoubleEdgeWeight_of_lt p.length hij]
  simp only [show i.val ≠ 0 by omega, false_and, ↓reduceIte, show ¬(3 ≤ i.val) by omega]
  rcases eq_or_ne j.val 2 with hj2 | hj2
  · have hi1 : i.val = 1 := by omega
    rw [forkedDoubleEdgeMap_one p d far hi1, forkedDoubleEdgeMap_two p d far hj2]
    exact h.diagram_weight_eq_zero_of_not_adj
      (isAcyclic_not_adj_third hacyc (hd_adj 0).symm (hd_adj 1))
  · rcases eq_or_ne j.val (p.length + 3) with hjend | hjend
    · rw [forkedDoubleEdgeMap_end p d far hjend]
      have hno (r : Fin 2) : ¬h.diagram.graph.Adj (d r) far := by
        rcases Nat.eq_zero_or_pos p.length with hp0 | _
        · have := SimpleGraph.Walk.eq_of_length_eq_zero hp0; subst this
          exact isAcyclic_not_adj_third hacyc (hd_adj r).symm hfar_adj
        · exact hacyc.not_adj_of_adj_start_of_adj_end (hd_adj r) (hd_off r) hfar_adj hfar_off
      rcases hi12 with hi1 | hi2
      · rw [forkedDoubleEdgeMap_one p d far hi1]; exact h.diagram_weight_eq_zero_of_not_adj (hno 0)
      · rw [forkedDoubleEdgeMap_two p d far hi2]; exact h.diagram_weight_eq_zero_of_not_adj (hno 1)
    · rw [forkedDoubleEdgeMap_mid p d far (by omega) hjend]
      have hno (r : Fin 2) := mt (hacyc.adj_getVert_iff_eq_zero hp (hd_adj r) (hd_ne_snd r)
        (j := j.val - 2) (by omega)).mp (by omega)
      rcases hi12 with hi1 | hi2
      · rw [forkedDoubleEdgeMap_one p d far hi1]; exact h.diagram_weight_eq_zero_of_not_adj (hno 0)
      · rw [forkedDoubleEdgeMap_two p d far hi2]; exact h.diagram_weight_eq_zero_of_not_adj (hno 1)

private theorem forkedDoubleEdgeMap_weight_lt (h : B.IsSkewSymmetrizer s)
    (hacyc : h.diagram.graph.IsAcyclic) {c near far : K} {d : Fin 2 → K}
    {p : h.diagram.graph.Walk c near} (hp : p.IsPath)
    (hd_adj : ∀ r, h.diagram.graph.Adj c (d r)) (hd_off : ∀ r, d r ∉ p.support)
    (hfar_adj : h.diagram.graph.Adj near far) (hfar_off : far ∉ p.support)
    (hw_far : h.diagram.weight near far = 2) (hd_w : ∀ r, h.diagram.weight c (d r) = 1)
    (hp_w : ∀ k < p.length, h.diagram.weight (p.getVert k) (p.getVert (k + 1)) = 1)
    {i j : Fin (p.length + 4)} (hij : i.val < j.val) :
    h.diagram.weight (forkedDoubleEdgeMap p d far i) (forkedDoubleEdgeMap p d far j) =
      ExchangeDiagram.forkedDoubleEdgeWeight p.length i j := by
  rcases lt_or_ge i.val 3 with hi3 | hi3
  · rcases eq_or_ne i.val 0 with hi0 | hi0
    · exact forkedDoubleEdgeMap_weight_lt_zero h hacyc hp hfar_adj hfar_off hw_far hd_w hp_w hij hi0
    · exact forkedDoubleEdgeMap_weight_lt_one_two h hacyc hp hd_adj hd_off hfar_adj hfar_off hij
        (by omega)
  · have hfar_ne_pen : far ≠ p.penultimate :=
      fun heq ↦ hfar_off (heq ▸ p.getVert_mem_support (p.length - 1))
    have hiend : i.val ≠ p.length + 3 := by omega
    rw [forkedDoubleEdgeMap_mid p d far hi3 hiend,
      ExchangeDiagram.forkedDoubleEdgeWeight_of_lt p.length hij]
    rcases eq_or_ne j.val (p.length + 3) with hjend | hjend
    · rw [forkedDoubleEdgeMap_end p d far hjend]
      have hadj := hacyc.adj_getVert_iff_eq_length hp hfar_adj hfar_ne_pen
        (j := i.val - 2) (by omega)
      by_cases hilast : i.val = p.length + 2
      · have hiv : p.getVert (i.val - 2) = near := by
          rw [show i.val - 2 = p.length by omega, p.getVert_length]
        rw [hiv, hw_far]; split_ifs <;> first | (exfalso; omega) | rfl
      · have hno : ¬h.diagram.graph.Adj (p.getVert (i.val - 2)) far :=
          fun hc ↦ hilast (by have := hadj.mp hc.symm; omega)
        rw [h.diagram_weight_eq_zero_of_not_adj hno]
        split_ifs <;> first | (exfalso; omega) | rfl
    · rw [forkedDoubleEdgeMap_mid p d far (by omega) hjend]
      have hadj := hacyc.adj_getVert_iff_succ hp (i := i.val - 2) (j := j.val - 2)
        (by omega) (by omega)
      by_cases hsucc : j.val = i.val + 1
      · have hsucc' : i.val - 2 + 1 = j.val - 2 := by omega
        rw [← hsucc', hp_w (i.val - 2) (by omega)]
        split_ifs <;> first | (exfalso; omega) | rfl
      · have hno : ¬h.diagram.graph.Adj (p.getVert (i.val - 2)) (p.getVert (j.val - 2)) :=
          fun hc ↦ hsucc (by rcases hadj.mp hc with hc' | hc' <;> omega)
        rw [h.diagram_weight_eq_zero_of_not_adj hno]
        split_ifs <;> first | (exfalso; omega) | rfl

private theorem exists_path_away_from_double_edge (h : B.IsSkewSymmetrizer s)
    (htree : h.diagram.graph.IsTree) {u v : K} (huv : h.diagram.weight u v = 2) (c : K) :
    ∃ (near far : K) (p : h.diagram.graph.Walk c near), p.IsPath ∧
      h.diagram.graph.Adj near far ∧ far ∉ p.support ∧ h.diagram.weight near far = 2 := by
  classical
  have hadj_uv : h.diagram.graph.Adj u v :=
    (h.diagram.graph_adj_iff_weight_pos u v).mpr (by rw [huv]; norm_num)
  obtain ⟨p₀, hp₀⟩ := (htree.connected.preconnected c u).exists_isPath
  by_cases hv : v ∈ p₀.support
  · exact ⟨v, u, p₀.takeUntil v hv, hp₀.takeUntil hv, hadj_uv.symm,
      end_notMem_support_takeUntil hp₀ hv hadj_uv.ne.symm,
      (ExchangeDiagram.weight_symm _ u v).trans huv⟩
  · exact ⟨u, v, p₀, hp₀, hadj_uv, hv, huv⟩

private theorem degree_le_two_of_exists_weight_eq_two [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    [SimpleGraph.LocallyFinite h.diagram.graph]
    (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hno3 : ∀ a b, h.diagram.weight a b ≠ 3) {u v : K} (huv : h.diagram.weight u v = 2)
    (c : K) : h.diagram.graph.degree c ≤ 2 := by
  by_contra hc
  obtain ⟨near, far, p, hp, hfar_adj, hfar_off, hw_far⟩ :=
    exists_path_away_from_double_edge h htree huv c
  let ex : K := if p.length = 0 then far else p.snd
  obtain ⟨d, hd_inj, hd_adj, hd_ne⟩ :=
    h.diagram.graph.exists_injective_adj_ne_of_lt_degree
      (by omega : 2 < h.diagram.graph.degree c) ex
  have hd_off : ∀ r, d r ∉ p.support := fun r hmem ↦ by
    rcases Nat.eq_zero_or_pos p.length with hp0 | hpos
    · cases p with
      | nil => exact (hd_adj r).ne (by simpa using hmem : d r = c).symm
      | cons _ _ => simp at hp0
    · exact hd_ne r (by
        dsimp only [ex]
        rw [ite_eq_right hpos.ne']
        exact htree.isAcyclic.eq_snd_of_adj_start hp (hd_adj r) hmem)
  have hd_far : ∀ r, d r ≠ far := fun r ↦ by
    rcases Nat.eq_zero_or_pos p.length with hp0 | hpos
    · simpa [ex, hp0] using hd_ne r
    · exact htree.isAcyclic.ne_of_adj_start_of_adj_end (ne_of_path_length_pos hp hpos)
        (hd_adj r) (hd_off r) hfar_adj
  have hd_w : ∀ r, h.diagram.weight c (d r) = 1 := fun r ↦
    (h.weight_eq_one_or_two_of_adj htwo hno3 (hd_adj r)).resolve_right fun h2 ↦ by
      have hdc : d r ∈ s(near, far) := by
        rw [← eq_sym2_of_weight_eq_two h htree htwo hno3 h2 hw_far]; simp
      simp only [Sym2.mem_iff] at hdc
      rcases hdc with hdc | hdc
      · exact hd_off r (hdc ▸ p.end_mem_support)
      · exact hd_far r hdc
  have hp_w : ∀ k < p.length, h.diagram.weight (p.getVert k) (p.getVert (k + 1)) = 1 :=
    fun k hk ↦
      (h.weight_eq_one_or_two_of_adj htwo hno3 (p.adj_getVert_succ hk)).resolve_right fun h2 ↦ by
        have hfm : far ∈ s(p.getVert k, p.getVert (k + 1)) := by
          rw [eq_sym2_of_weight_eq_two h htree htwo hno3 h2 hw_far]; simp
        simp only [Sym2.mem_iff] at hfm
        rcases hfm with hfm | hfm <;> exact hfar_off (hfm ▸ p.getVert_mem_support _)
  have hinj := forkedDoubleEdgeMap_injective hp hd_inj hd_off hd_far hfar_off
  refine ExchangeDiagram.not_isTwoFinite_forkedDoubleEdge p.length
    (Γ := h.diagram.subdiagram (forkedDoubleEdgeMap p d far))
    (subdiagram_weight_eq_of_lt (ExchangeDiagram.forkedDoubleEdgeWeight_symm p.length)
      (ExchangeDiagram.forkedDoubleEdgeWeight_self p.length) _ fun i j hij ↦
        forkedDoubleEdgeMap_weight_lt h htree.isAcyclic hp hd_adj hd_off hfar_adj hfar_off
          hw_far hd_w hp_w hij) ?_ (htwo.subdiagram hinj)
  rw [ExchangeDiagram.subdiagram_graph]
  exact htree.isAcyclic.of_comap ⟨_, hinj⟩

private theorem doubleEdgeCartanMatrix_apply_eq_path {p q n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = n) (a b : Fin p ⊕ Fin q) :
    doubleEdgeCartanMatrix p q a b =
      if a = b then 2
      else if a = Sum.inr ⟨q - 1, by omega⟩ ∧ b = Sum.inl ⟨p - 1, by omega⟩ then -2
      else if (finSumFinRevEquiv p q n hpq a : ℕ) + 1 =
          (finSumFinRevEquiv p q n hpq b : ℕ) ∨
          (finSumFinRevEquiv p q n hpq b : ℕ) + 1 =
            (finSumFinRevEquiv p q n hpq a : ℕ) then -1 else 0 := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [doubleEdgeCartanMatrix_inl_inl, doubleEdgeCartanMatrix_inr_inr,
      doubleEdgeCartanMatrix_inl_inr, doubleEdgeCartanMatrix_inr_inl, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, false_and, and_false, ite_false,
      finSumFinRevEquiv_inl_val, finSumFinRevEquiv_inr_val, Fin.ext_iff]
  · have := a.isLt; have := b.isLt; rw [chainEntry_def]; split_ifs <;> omega
  · have := a.isLt; have := b.isLt; split_ifs <;> omega
  · have := a.isLt; have := b.isLt; split_ifs <;> omega
  · have := a.isLt; have := b.isLt; rw [chainEntry_def]; split_ifs <;> omega

private theorem exists_oriented_doubleEdge_pair [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    {u v : K} (huv : h.diagram.weight u v = 2) :
    ∃ x y : K, B.cartanCompanion y x = -2 ∧ B.cartanCompanion x y = -1 ∧
      h.diagram.weight x y = 2 := by
  have hne : u ≠ v := (h.diagram.graph_adj_iff_weight_pos u v).mpr (by rw [huv]; norm_num) |>.ne
  have hmul2 : B.cartanCompanion u v * B.cartanCompanion v u = 2 := by
    have hz : ((B.cartanCompanion u v * B.cartanCompanion v u : ℤ) : ℝ) = 2 := by
      rw [← h.diagram_weight_eq_cartanCompanion_mul hne, huv]
    exact_mod_cast hz
  rcases Int.eq_neg_one_and_eq_neg_two_or_of_mul_eq_two
    (B.cartanCompanion_nonpos_of_ne hne) hmul2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨u, v, h2, h1, huv⟩
  · exact ⟨v, u, h1, h2, (ExchangeDiagram.weight_symm _ u v).trans huv⟩

private theorem doubleEdge_reindex_of_path [DecidableEq K] [Finite K]
    (h : B.IsSkewSymmetrizer s) [SimpleGraph.LocallyFinite h.diagram.graph]
    (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hno3 : ∀ a b, h.diagram.weight a b ≠ 3) (hdeg : ∀ c, h.diagram.graph.degree c ≤ 2)
    {u v : K} (huv : h.diagram.weight u v = 2) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∃ e : K ≃ Fin p ⊕ Fin q,
      ∀ i j, B.cartanCompanion i j = doubleEdgeCartanMatrix p q (e i) (e j) := by
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨x, y, hxy, hyx, hxy_w⟩ := h.exists_oriented_doubleEdge_pair huv
  obtain ⟨iso₀⟩ := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg
  have hadj_xy : h.diagram.graph.Adj x y :=
    (h.diagram.graph_adj_iff_weight_pos x y).mpr (by rw [hxy_w]; norm_num)
  obtain ⟨iso, horder⟩ : ∃ iso : h.diagram.graph ≃g SimpleGraph.pathGraph (Fintype.card K),
      (iso x : ℕ) + 1 = (iso y : ℕ) := by
    rcases (iso₀.adj_iff_of_pathGraph x y).mp hadj_xy with hord | hord
    · exact ⟨iso₀, hord⟩
    · have := (iso₀ x).isLt; have := (iso₀ y).isLt
      exact ⟨iso₀.trans (pathGraphRevIso (Fintype.card K)),
        by simp [pathGraphRevIso_apply]; omega⟩
  let n := Fintype.card K; let p := (iso x : ℕ) + 1; let q := n - p
  have hp : 0 < p := Nat.succ_pos _
  have hpq : p + q = n := by have := (iso y).isLt; dsimp [p, q]; omega
  have hq : 0 < q := by have := (iso y).isLt; dsimp [p, q]; omega
  let e : K ≃ Fin p ⊕ Fin q := iso.toEquiv.trans (finSumFinRevEquiv p q n hpq).symm
  have hex : e x = Sum.inl ⟨p - 1, by omega⟩ :=
    (finSumFinRevEquiv p q n hpq).injective (Fin.ext (by simp [e, p]))
  have hey : e y = Sum.inr ⟨q - 1, by omega⟩ :=
    (finSumFinRevEquiv p q n hpq).injective (Fin.ext (by simp [e, p, q]; omega))
  refine ⟨p, q, hp, hq, e, fun i j ↦ ?_⟩
  rw [doubleEdgeCartanMatrix_apply_eq_path hp hq hpq, ← hex, ← hey]
  rcases eq_or_ne i j with rfl | hij
  · simp [Matrix.cartanCompanion_apply_self]
  · rw [ite_eq_right (fun h' ↦ hij (e.injective h'))]
    by_cases hpair : e i = e y ∧ e j = e x
    · rcases (e.injective hpair.1), (e.injective hpair.2) with ⟨rfl, rfl⟩
      rw [ite_eq_left hpair, hxy]
    · rw [ite_eq_right hpair]
      have hconsec : ((finSumFinRevEquiv p q n hpq (e i) : ℕ) + 1 =
          (finSumFinRevEquiv p q n hpq (e j) : ℕ) ∨
          (finSumFinRevEquiv p q n hpq (e j) : ℕ) + 1 =
            (finSumFinRevEquiv p q n hpq (e i) : ℕ)) ↔ h.diagram.graph.Adj i j := by
        simp only [e, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Equiv.apply_symm_apply]
        rw [iso.adj_iff_of_pathGraph]
      by_cases hadj : h.diagram.graph.Adj i j
      · rw [ite_eq_left (hconsec.mpr hadj)]
        by_cases hrev : i = x ∧ j = y
        · rcases hrev with ⟨rfl, rfl⟩; exact hyx
        · exact h.cartanCompanion_eq_neg_one_of_diagram_weight_eq_one hij
            ((h.weight_eq_one_or_two_of_adj htwo hno3 hadj).resolve_right fun h2 ↦ by
              have hs := eq_sym2_of_weight_eq_two h htree htwo hno3 h2 hxy_w
              simp only [Sym2.eq_iff] at hs
              rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                first | exact hrev ⟨rfl, rfl⟩ | exact hpair ⟨rfl, rfl⟩)
      · rw [ite_eq_right (fun hp' ↦ hadj (hconsec.mp hp')), B.cartanCompanion_apply_eq_zero_iff]
        exact ⟨hij, not_ne_iff.mp fun hnz ↦ hadj (h.diagram_graph_adj_iff.mpr ⟨hij, hnz⟩)⟩

private theorem not_affineF4_of_doubleEdge_map [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (htwo : h.diagram.IsTwoFinite) {p q : ℕ} (e : K ≃ Fin p ⊕ Fin q)
    (he : ∀ i j : K, i ≠ j →
      ((B.cartanCompanion i j * B.cartanCompanion j i : ℤ) : ℝ) =
        |((doubleEdgeCartanMatrix p q (e i) (e j) *
            doubleEdgeCartanMatrix p q (e j) (e i) : ℤ) : ℝ)|)
    (g : Fin 5 → Fin p ⊕ Fin q) (hg_inj : Function.Injective g)
    (hg_w : ∀ a b : Fin 5, a.val < b.val →
      |((doubleEdgeCartanMatrix p q (g a) (g b) *
          doubleEdgeCartanMatrix p q (g b) (g a) : ℤ) : ℝ)| =
        ExchangeDiagram.affineF4Weight a b) :
    False := by
  let f : Fin 5 → K := e.symm ∘ g
  have hf_inj : Function.Injective f := e.symm.injective.comp hg_inj
  refine ExchangeDiagram.not_isTwoFinite_affineF4 (Γ := h.diagram.subdiagram f)
    (subdiagram_weight_eq_of_lt
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [ExchangeDiagram.affineF4Weight_apply])
      (fun a ↦ by fin_cases a <;> norm_num [ExchangeDiagram.affineF4Weight_apply])
      f fun a b hab ↦ ?_) (htwo.subdiagram hf_inj)
  have hne : f a ≠ f b := hf_inj.ne (Fin.ne_of_lt hab)
  rw [h.diagram_weight_eq_cartanCompanion_mul hne, he (f a) (f b) hne]
  simp only [f, Function.comp_apply, Equiv.apply_symm_apply]
  exact hg_w a b hab

private lemma abs_mul_doubleEdge_inl_inl {p q : ℕ} (a b : Fin p) :
    |((doubleEdgeCartanMatrix p q (.inl a) (.inl b) *
        doubleEdgeCartanMatrix p q (.inl b) (.inl a) : ℤ) : ℝ)| =
      if a.val = b.val then 4
      else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0 := by
  have hz : |(doubleEdgeCartanMatrix p q (.inl a) (.inl b) *
      doubleEdgeCartanMatrix p q (.inl b) (.inl a) : ℤ)| =
      if a.val = b.val then 4
      else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0 := by
    simp only [doubleEdgeCartanMatrix_inl_inl, chainEntry_def]
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [← Int.cast_abs, hz]
  split_ifs <;> simp

private lemma abs_mul_doubleEdge_inr_inr {p q : ℕ} (a b : Fin q) :
    |((doubleEdgeCartanMatrix p q (.inr a) (.inr b) *
        doubleEdgeCartanMatrix p q (.inr b) (.inr a) : ℤ) : ℝ)| =
      if a.val = b.val then 4
      else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0 := by
  have hz : |(doubleEdgeCartanMatrix p q (.inr a) (.inr b) *
      doubleEdgeCartanMatrix p q (.inr b) (.inr a) : ℤ)| =
      if a.val = b.val then 4
      else if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0 := by
    simp only [doubleEdgeCartanMatrix_inr_inr, chainEntry_def]
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [← Int.cast_abs, hz]
  split_ifs <;> simp

private lemma abs_mul_doubleEdge_inl_inr {p q : ℕ} (a : Fin p) (b : Fin q) :
    |((doubleEdgeCartanMatrix p q (.inl a) (.inr b) *
        doubleEdgeCartanMatrix p q (.inr b) (.inl a) : ℤ) : ℝ)| =
      if a.val + 1 = p ∧ b.val + 1 = q then 2 else 0 := by
  have hz : |(doubleEdgeCartanMatrix p q (.inl a) (.inr b) *
      doubleEdgeCartanMatrix p q (.inr b) (.inl a) : ℤ)| =
      if a.val + 1 = p ∧ b.val + 1 = q then 2 else 0 := by
    simp only [doubleEdgeCartanMatrix_inl_inr, doubleEdgeCartanMatrix_inr_inl]
    by_cases h : a.val + 1 = p ∧ b.val + 1 = q
    · simp [h]
    · simp [h, show ¬(b.val + 1 = q ∧ a.val + 1 = p) from fun h' ↦ h ⟨h'.2, h'.1⟩]
  rw [← Int.cast_abs, hz]
  split_ifs <;> simp

private lemma abs_mul_doubleEdge_inr_inl {p q : ℕ} (a : Fin q) (b : Fin p) :
    |((doubleEdgeCartanMatrix p q (.inr a) (.inl b) *
        doubleEdgeCartanMatrix p q (.inl b) (.inr a) : ℤ) : ℝ)| =
      if a.val + 1 = q ∧ b.val + 1 = p then 2 else 0 := by
  have hz : |(doubleEdgeCartanMatrix p q (.inr a) (.inl b) *
      doubleEdgeCartanMatrix p q (.inl b) (.inr a) : ℤ)| =
      if a.val + 1 = q ∧ b.val + 1 = p then 2 else 0 := by
    simp only [doubleEdgeCartanMatrix_inl_inr, doubleEdgeCartanMatrix_inr_inl]
    by_cases h : a.val + 1 = q ∧ b.val + 1 = p
    · simp [h]
    · simp [h, show ¬(b.val + 1 = p ∧ a.val + 1 = q) from fun h' ↦ h ⟨h'.2, h'.1⟩]
  rw [← Int.cast_abs, hz]
  split_ifs <;> simp

private lemma doubleEdge_abs_mul_swap {p q : ℕ} (x y : Fin p ⊕ Fin q) :
    |((doubleEdgeCartanMatrix q p x.swap y.swap *
        doubleEdgeCartanMatrix q p y.swap x.swap : ℤ) : ℝ)| =
      |((doubleEdgeCartanMatrix p q x y * doubleEdgeCartanMatrix p q y x : ℤ) : ℝ)| := by
  cases x <;> cases y <;>
    simp only [Sum.swap_inl, Sum.swap_inr, abs_mul_doubleEdge_inl_inl, abs_mul_doubleEdge_inr_inr,
      abs_mul_doubleEdge_inl_inr, abs_mul_doubleEdge_inr_inl]

private theorem not_affineF4_of_doubleEdge_ordered [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (htwo : h.diagram.IsTwoFinite) {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (e : K ≃ Fin a ⊕ Fin b)
    (he : ∀ i j : K, i ≠ j →
      ((B.cartanCompanion i j * B.cartanCompanion j i : ℤ) : ℝ) =
        |((doubleEdgeCartanMatrix a b (e i) (e j) *
            doubleEdgeCartanMatrix a b (e j) (e i) : ℤ) : ℝ)|) :
    False := by
  let g : Fin 5 → Fin a ⊕ Fin b
    | ⟨0, _⟩ => .inl ⟨a - 3, by omega⟩
    | ⟨1, _⟩ => .inl ⟨a - 2, by omega⟩
    | ⟨2, _⟩ => .inl ⟨a - 1, by omega⟩
    | ⟨3, _⟩ => .inr ⟨b - 1, by omega⟩
    | ⟨4, _⟩ => .inr ⟨b - 2, by omega⟩
  refine not_affineF4_of_doubleEdge_map h htwo e he g ?_ ?_
  · intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp only [g, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq] at hxy <;>
      first | rfl | omega | contradiction
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> dsimp only at hxy <;>
      first
      | exact False.elim (by omega)
      | (dsimp only [g]
         first
         | rw [abs_mul_doubleEdge_inl_inl]
         | rw [abs_mul_doubleEdge_inr_inr]
         | rw [abs_mul_doubleEdge_inl_inr]
         norm_num [ExchangeDiagram.affineF4Weight_apply]
         (try split_ifs) <;> first | (intros; omega) | norm_num)

private theorem affineF4_admissible_of_doubleEdge [DecidableEq K] (h : B.IsSkewSymmetrizer s)
    (htwo : h.diagram.IsTwoFinite) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (e : K ≃ Fin p ⊕ Fin q)
    (he : ∀ i j, B.cartanCompanion i j = doubleEdgeCartanMatrix p q (e i) (e j)) :
    q = 1 ∨ p = 1 ∨ (p = 2 ∧ q = 2) := by
  by_contra hadm
  have hmul : ∀ i j : K, i ≠ j →
      ((B.cartanCompanion i j * B.cartanCompanion j i : ℤ) : ℝ) =
        |((doubleEdgeCartanMatrix p q (e i) (e j) *
            doubleEdgeCartanMatrix p q (e j) (e i) : ℤ) : ℝ)| := fun i j hij ↦ by
    have hnn := mul_nonneg_of_nonpos_of_nonpos
      (B.cartanCompanion_nonpos_of_ne hij) (B.cartanCompanion_nonpos_of_ne hij.symm)
    rw [he, he] at hnn ⊢
    exact_mod_cast (abs_of_nonneg hnn).symm
  have hge2 : (3 ≤ p ∧ 2 ≤ q) ∨ (2 ≤ p ∧ 3 ≤ q) := by omega
  rcases hge2 with ⟨hp3, hq2⟩ | ⟨hp2, hq3⟩
  · exact not_affineF4_of_doubleEdge_ordered h htwo hp3 hq2 e hmul
  · refine not_affineF4_of_doubleEdge_ordered h htwo hq3 hp2 (e.trans (Equiv.sumComm _ _))
      fun i j hij ↦ (hmul i j hij).trans ?_
    simpa [Equiv.sumComm] using (doubleEdge_abs_mul_swap (e i) (e j)).symm

/-- If a finite skew-symmetrizable integer matrix has a 2-finite tree diagram with no weight-`3`
edge and at least one weight-`2` edge, then its Cartan companion is of finite type. -/
theorem isFiniteType_cartanCompanion_of_isTree_of_exists_weight_eq_two [DecidableEq K] [Finite K]
    (h : B.IsSkewSymmetrizer s) (htree : h.diagram.graph.IsTree) (htwo : h.diagram.IsTwoFinite)
    (hno3 : ∀ a b, h.diagram.weight a b ≠ 3) {u v : K} (huv : h.diagram.weight u v = 2) :
    TauCeti.IsFiniteType B.cartanCompanion := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hdeg : ∀ c, h.diagram.graph.degree c ≤ 2 :=
    h.degree_le_two_of_exists_weight_eq_two htree htwo hno3 huv
  obtain ⟨p, q, hp, hq, e, he⟩ := h.doubleEdge_reindex_of_path htree htwo hno3 hdeg huv
  have hadm := h.affineF4_admissible_of_doubleEdge htwo hp hq e he
  have hsub : B.cartanCompanion = (doubleEdgeCartanMatrix p q).submatrix e e := Matrix.ext he
  rw [hsub]
  exact ((isFiniteType_doubleEdgeCartanMatrix_iff hp hq).mpr hadm).submatrix e.injective

end DoubleEdge

end Matrix.IsSkewSymmetrizer
