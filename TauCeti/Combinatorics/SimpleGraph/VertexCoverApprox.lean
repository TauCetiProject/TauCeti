/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SetFamily.FractionalCover
public import TauCeti.Combinatorics.SimpleGraph.FractionalVertexCover
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SetFamily.Pricing

/-!
# Vertex cover 2-approximation: LP rounding and Bar-Yehuda–Even pricing

For a finite simple graph `G` on a vertex type `V`, the fractional vertex covers of `G` coincide
with the fractional covers of the incidence set system `v ↦ G.incidenceFinset v`, indexed by the
vertices and covering the edges `G.edgeFinset`. Every edge of `G` belongs to exactly two incidence
sets, so this set system has frequency `f = 2`.

This incidence bridge specializes frequency rounding and pricing for set systems to weighted vertex
cover:

* **LP rounding (Hochbaum / Erickson)**: for nonnegative vertex weights `w` and any fractional
  vertex cover `x ∈ G.fractionalVertexCovers`, the rounded vertex set `{v | 1 / 2 ≤ x v}` is a
  vertex cover of `G` whose total weight is at most `2 * ∑ᶠ v, w v * x v`.
* **Weak duality and edge pricing (Bar-Yehuda and Even)**: if nonnegative edge prices
  `y : Sym2 V → ℝ` satisfy `∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v` at every vertex `v`, then the
  total edge price is at most the weight of every fractional (and integral) vertex cover, and the
  tight vertices `{v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v}` have total weight at most twice the
  total edge price. For nonnegative `w`, a feasible edge pricing whose tight vertices form a vertex
  cover exists, yielding a vertex cover of weight at most twice that of every fractional and
  integral vertex cover.

## Main statements

* `SimpleGraph.card_filter_mem_incidenceFinset_of_mem_edgeSet` and
  `SimpleGraph.card_filter_mem_incidenceFinset_le_two`: the incidence set system has frequency `2`.
* `SimpleGraph.mem_fractionalVertexCovers_iff_isFractionalCover`: fractional vertex covers of `G`
  are precisely fractional covers of the incidence set system.
* `SimpleGraph.isVertexCover_and_finsum_weight_half_le_le_two_mul`: LP rounding 2-approximation.
* `SimpleGraph.finsum_edge_le_finsum_weight_mul`: weak duality between edge pricing and fractional
  vertex cover.
* `SimpleGraph.finsum_tight_weight_le_two_mul_finsum_edge` and
  `SimpleGraph.finsum_tight_weight_le_two_mul_finsum_mul`: the pricing 2-approximation bound for
  tight vertices.
* `SimpleGraph.exists_edge_pricing_tight_isVertexCover` and
  `SimpleGraph.exists_isVertexCover_finsum_weight_le_two_mul`: Bar-Yehuda–Even existence of a
  tight edge pricing and a 2-approximate vertex cover.
* `SimpleGraph.half_card_le_finsum_of_mem_fractionalVertexCovers_top`: exact fractional optimum
  `n / 2` for complete graphs on `n ≥ 2` vertices, certified by uniform edge pricing.

## References

* R. Bar-Yehuda and S. Even, *A linear-time approximation algorithm for the weighted vertex cover
  problem*, J. Algorithms 2 (1981), 198–203.
* J. Erickson, *Algorithms*, Section J.6 (LP rounding for vertex cover).
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Section 1.3–1.5,
  pp. 19–24, and Section 7.1, Theorem 7.1, p. 162.
-/

public section

open Finset

namespace SimpleGraph

section Main

variable {V : Type*} (G : SimpleGraph V)

/-! ### Incidence set-system bridge -/

variable {G}

/-- A set of vertices is a vertex cover if and only if every edge of `G` has an endpoint in it. -/
theorem isVertexCover_iff_forall_mem_edgeSet {C : Set V} :
    G.IsVertexCover C ↔ ∀ e ∈ G.edgeSet, ∃ v ∈ C, v ∈ e := by
  refine ⟨fun hC e he ↦ ?_, fun h u v huv ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ u v =>
      rcases hC (G.mem_edgeSet.mp he) with hu | hv
      · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
      · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
  · obtain ⟨w, hwC, hwe⟩ := h s(u, v) (G.mem_edgeSet.mpr huv)
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact .inl hwC
    · exact .inr hwC

/-- A set of vertices is a vertex cover if and only if its incident-edge sets cover every edge
incident to any vertex. -/
theorem isVertexCover_iff_incidenceSet {C : Set V} :
    G.IsVertexCover C ↔ ∀ u, ∀ e ∈ G.incidenceSet u, ∃ v ∈ C, e ∈ G.incidenceSet v := by
  rw [isVertexCover_iff_forall_mem_edgeSet]
  refine ⟨fun h _ e he ↦ ?_, fun h e he ↦ ?_⟩
  · have hed : e ∈ G.edgeSet := G.incidenceSet_subset _ he
    obtain ⟨v, hvC, hve⟩ := h e hed
    exact ⟨v, hvC, hed, hve⟩
  · induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨v, hvC, -, hve⟩ := h u s(u, w) ⟨he, Sym2.mem_mk_left u w⟩
      exact ⟨v, hvC, hve⟩

/-- For a locally finite graph, a set of vertices is a vertex cover if and only if the incidence
finsets of its vertices cover the incidence set system `v ↦ G.incidenceFinset v`. -/
theorem isVertexCover_iff_incidenceFinset [∀ v, Fintype (G.incidenceSet v)] {C : Set V} :
    G.IsVertexCover C ↔ ∀ u, ∀ e ∈ G.incidenceFinset u, ∃ v ∈ C, e ∈ G.incidenceFinset v := by
  simp only [mem_incidenceFinset]
  exact isVertexCover_iff_incidenceSet

variable (G) in
/-- The union of the incidence finsets of all vertices is the finset of all edges of `G`. -/
@[simp]
theorem biUnion_incidenceFinset_eq_edgeFinset [Fintype V] [DecidableEq V]
    [Fintype G.edgeSet] [∀ v, Fintype (G.incidenceSet v)] :
    univ.biUnion (fun v ↦ G.incidenceFinset v) = G.edgeFinset := by
  ext e
  simp only [mem_biUnion, mem_univ, true_and, mem_incidenceFinset, mem_edgeFinset]
  refine ⟨fun ⟨v, hv⟩ ↦ G.incidenceSet_subset v hv, fun he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, he, Sym2.mem_mk_left u v⟩

/-- The vertices incident to an edge `s(u, w)` of `G` are exactly `u` and `w`. -/
theorem filter_mem_incidenceFinset_mk [Fintype V] [DecidableEq V]
    [∀ v, Fintype (G.incidenceSet v)] {u w : V} (h : G.Adj u w) :
    univ.filter (fun v ↦ s(u, w) ∈ G.incidenceFinset v) = {u, w} := by
  ext v
  simp [incidenceSet, h, Sym2.mem_iff]

/-- Summing `x` over the vertices incident to an edge `s(u, w)` yields `x u + x w`. -/
theorem sum_filter_mem_incidenceFinset_mk [Fintype V] [DecidableEq V]
    [∀ v, Fintype (G.incidenceSet v)] {M : Type*} [AddCommMonoid M]
    {u w : V} (h : G.Adj u w) (x : V → M) :
    ∑ v with s(u, w) ∈ G.incidenceFinset v, x v = x u + x w := by
  rw [filter_mem_incidenceFinset_mk h, sum_pair h.ne]

/-- Every edge of `G` belongs to the incidence finsets of exactly two vertices. -/
theorem card_filter_mem_incidenceFinset_of_mem_edgeSet [Fintype V] [DecidableEq V]
    [∀ v, Fintype (G.incidenceSet v)] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    #{v : V | e ∈ G.incidenceFinset v} = 2 := by
  induction e using Sym2.ind with
  | _ u w =>
    have h : G.Adj u w := G.mem_edgeSet.mp he
    rw [filter_mem_incidenceFinset_mk h, card_pair h.ne]

variable (G) in
/-- Every unordered pair of vertices belongs to the incidence finsets of at most two vertices
(two for edges of `G`, zero otherwise). -/
theorem card_filter_mem_incidenceFinset_le_two [Fintype V] [DecidableEq V]
    [∀ v, Fintype (G.incidenceSet v)] (e : Sym2 V) :
    #{v : V | e ∈ G.incidenceFinset v} ≤ 2 := by
  by_cases he : e ∈ G.edgeSet
  · exact (card_filter_mem_incidenceFinset_of_mem_edgeSet he).le
  · have hempty : univ.filter (fun v ↦ e ∈ G.incidenceFinset v) = ∅ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_incidenceFinset, notMem_empty, iff_false]
      exact fun hv ↦ he (G.incidenceSet_subset v hv)
    simp [hempty]

/-- On a finite graph, the fractional vertex covers of `G` are precisely the fractional covers of
the incidence set system `v ↦ G.incidenceFinset v`. -/
theorem mem_fractionalVertexCovers_iff_isFractionalCover [Fintype V] [DecidableEq V]
    [∀ v, Fintype (G.incidenceSet v)] {x : V → ℝ} :
    x ∈ G.fractionalVertexCovers ↔ TauCeti.IsFractionalCover (fun v ↦ G.incidenceFinset v) x := by
  rw [mem_fractionalVertexCovers, TauCeti.isFractionalCover_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w e he ↦ ?_, fun h u w huw ↦ ?_⟩
  · have hed : e ∈ G.edgeSet := G.incidenceSet_subset w (mem_incidenceFinset.mp he)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp hed
      rw [sum_filter_mem_incidenceFinset_mk huv]
      exact h huv
  · have hmem : s(u, w) ∈ G.incidenceFinset u :=
      mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr huw, Sym2.mem_mk_left u w⟩
    simpa [sum_filter_mem_incidenceFinset_mk huw] using h u s(u, w) hmem

private theorem finsum_mul_indicator_one (C : Set V) (w : V → ℝ) :
    ∑ᶠ v, w v * C.indicator 1 v = ∑ᶠ v ∈ C, w v := by
  simp only [finsum_mem_def, ← Set.indicator_mul_right, Pi.one_apply, mul_one]

private theorem finsum_incidenceSet_eq_sum [∀ v, Fintype (G.incidenceSet v)]
    (y : Sym2 V → ℝ) (v : V) :
    ∑ᶠ e ∈ G.incidenceSet v, y e = ∑ e ∈ G.incidenceFinset v, y e := by
  rw [← coe_incidenceFinset, finsum_mem_coe_finset]

private theorem finsum_edgeSet_eq_sum [Fintype G.edgeSet] (y : Sym2 V → ℝ) :
    ∑ᶠ e ∈ G.edgeSet, y e = ∑ e ∈ G.edgeFinset, y e := by
  rw [← coe_edgeFinset, finsum_mem_coe_finset]

/-! ### LP rounding 2-approximation -/

variable (G) in
/-- The constant function `1 / 2` is a fractional vertex cover of every simple graph. -/
theorem const_half_mem_fractionalVertexCovers :
    (fun _ : V ↦ (1 / 2 : ℝ)) ∈ G.fractionalVertexCovers :=
  mem_fractionalVertexCovers.mpr ⟨fun _ ↦ by norm_num, fun _ _ _ ↦ by norm_num⟩

/-- Rounding at threshold `1 / 2`: if `1 ≤ x u + x v` on every edge `uv`, then the vertices
with `1 / 2 ≤ x v` form a vertex cover. No finiteness or nonnegativity of `x` is needed. -/
theorem isVertexCover_half_le {x : V → ℝ} (hx : ∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v) :
    G.IsVertexCover {v | 1 / 2 ≤ x v} := by
  intro u v huv
  by_contra h
  rw [not_or] at h
  simp only [Set.mem_ofPred_eq, not_le] at h
  linarith [hx huv]

/-- **LP rounding 2-approximation** for weighted vertex cover (Hochbaum / frequency rounding
with `f = 2`): for a finite graph, nonnegative vertex weights `w`, and any fractional vertex
cover `x`, the rounded set `{v | 1 / 2 ≤ x v}` is a vertex cover of weight at most
`2 * ∑ᶠ v, w v * x v`. -/
theorem isVertexCover_and_finsum_weight_half_le_le_two_mul [Finite V] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {x : V → ℝ} (hx : x ∈ G.fractionalVertexCovers) :
    G.IsVertexCover {v | 1 / 2 ≤ x v} ∧
      ∑ᶠ v ∈ {v | 1 / 2 ≤ x v}, w v ≤ 2 * ∑ᶠ v, w v * x v := by
  classical
  have := Fintype.ofFinite V
  have hfc := (mem_fractionalVertexCovers_iff_isFractionalCover (G := G)).mp hx
  have ⟨hcov, hbound⟩ := hfc.covers_and_finsum_cost_le_mul_of_card_le hw
    (G.card_filter_mem_incidenceFinset_le_two)
  have hset : {v : V | (1 : ℝ) ≤ ((2 : ℕ) : ℝ) * x v} = {v : V | 1 / 2 ≤ x v} := by
    ext v
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_⟩
  · rw [isVertexCover_iff_incidenceFinset]
    intro u e he
    obtain ⟨v, hv, hev⟩ := hcov u e he
    exact ⟨v, by rwa [← hset], hev⟩
  · rw [hset, Nat.cast_ofNat, ← finsum_eq_sum_of_fintype] at hbound
    exact hbound

/-- `Finset.sum` form of the LP rounding 2-approximation for a `[Fintype V]` graph. -/
theorem isVertexCover_and_sum_weight_half_le_le_two_mul [Fintype V] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {x : V → ℝ} [DecidablePred fun v ↦ (1 / 2 : ℝ) ≤ x v]
    (hx : x ∈ G.fractionalVertexCovers) :
    G.IsVertexCover {v | 1 / 2 ≤ x v} ∧
      ∑ v with 1 / 2 ≤ x v, w v ≤ 2 * ∑ v, w v * x v := by
  have ⟨hcov, hle⟩ := isVertexCover_and_finsum_weight_half_le_le_two_mul hw hx
  refine ⟨hcov, ?_⟩
  rw [← coe_filter_univ, finsum_mem_coe_finset, finsum_eq_sum_of_fintype] at hle
  exact hle

private theorem nonneg_of_isMin_fractionalVertexCovers [Finite V] {w : V → ℝ} {x : V → ℝ}
    (hx : x ∈ G.fractionalVertexCovers)
    (hopt : ∀ y ∈ G.fractionalVertexCovers, ∑ᶠ v, w v * x v ≤ ∑ᶠ v, w v * y v) (v₀ : V) :
    0 ≤ w v₀ := by
  classical
  have := Fintype.ofFinite V
  let y : V → ℝ := Function.update x v₀ (x v₀ + 1)
  have hle_pt (v : V) : x v ≤ y v := by
    by_cases hv : v = v₀
    · subst hv; simp [y]
    · simp [y, hv]
  have ⟨hx0, hxe⟩ := mem_fractionalVertexCovers.mp hx
  have hy : y ∈ G.fractionalVertexCovers :=
    mem_fractionalVertexCovers.mpr ⟨fun v ↦ (hx0 v).trans (hle_pt v),
      fun u v huv ↦ by linarith [hxe huv, hle_pt u, hle_pt v]⟩
  have hle := hopt y hy
  simp only [finsum_eq_sum_of_fintype] at hle
  have hsum : ∑ v, w v * y v = (∑ v, w v * x v) + w v₀ := by
    rw [← add_sum_erase _ _ (mem_univ v₀), ← add_sum_erase _ _ (mem_univ v₀)]
    have hrest : ∑ v ∈ univ.erase v₀, w v * y v = ∑ v ∈ univ.erase v₀, w v * x v :=
      sum_congr rfl fun v hv ↦ by simp [y, (mem_erase.mp hv).left]
    rw [hrest]
    simp only [y, Function.update_self]
    ring
  linarith

/-- Rounding a minimum-weight fractional vertex cover yields a vertex cover whose weight is at most
twice that of every fractional vertex cover. No sign condition on `w` is needed because a minimizer
exists only for nonnegative weights. -/
theorem isVertexCover_half_le_and_le_two_mul_of_isMin [Finite V] {w : V → ℝ} {x : V → ℝ}
    (hx : x ∈ G.fractionalVertexCovers)
    (hopt : ∀ y ∈ G.fractionalVertexCovers, ∑ᶠ v, w v * x v ≤ ∑ᶠ v, w v * y v) :
    G.IsVertexCover {v | 1 / 2 ≤ x v} ∧
      ∀ y ∈ G.fractionalVertexCovers, ∑ᶠ v ∈ {v | 1 / 2 ≤ x v}, w v ≤ 2 * ∑ᶠ v, w v * y v := by
  have hw := nonneg_of_isMin_fractionalVertexCovers hx hopt
  have hround := isVertexCover_and_finsum_weight_half_le_le_two_mul hw hx
  exact ⟨hround.left, fun y hy ↦ hround.right.trans (by linarith [hopt y hy])⟩

/-- Unweighted LP rounding: for a finite graph and any fractional vertex cover `x`, the rounded
vertex cover `{v | 1 / 2 ≤ x v}` has cardinality at most `2 * ∑ᶠ v, x v`. -/
theorem isVertexCover_and_ncard_half_le_le_two_mul_finsum [Finite V] {x : V → ℝ}
    (hx : x ∈ G.fractionalVertexCovers) :
    G.IsVertexCover {v | 1 / 2 ≤ x v} ∧ ({v | 1 / 2 ≤ x v}.ncard : ℝ) ≤ 2 * ∑ᶠ v, x v := by
  classical
  have := Fintype.ofFinite V
  have h := isVertexCover_and_finsum_weight_half_le_le_two_mul
    (w := fun _ : V ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hx
  refine ⟨h.left, ?_⟩
  have hcard : ∑ᶠ v ∈ {v | 1 / 2 ≤ x v}, (1 : ℝ) = ({v | 1 / 2 ≤ x v}.ncard : ℝ) := by
    rw [← Set.coe_toFinset {v | 1 / 2 ≤ x v}, finsum_mem_coe_finset, sum_const, nsmul_eq_mul,
      mul_one, Set.ncard_coe_finset]
  simpa only [hcard, one_mul] using h.right

/-- The vertex cover number of a finite graph is at most twice the total weight of any fractional
vertex cover. -/
theorem vertexCoverNum_toNat_le_two_mul_finsum [Finite V] {x : V → ℝ}
    (hx : x ∈ G.fractionalVertexCovers) :
    (G.vertexCoverNum.toNat : ℝ) ≤ 2 * ∑ᶠ v, x v := by
  have h := isVertexCover_and_ncard_half_le_le_two_mul_finsum hx
  have hle : G.vertexCoverNum.toNat ≤ {v | 1 / 2 ≤ x v}.ncard := by
    rw [Set.ncard_def]
    exact ENat.toNat_le_toNat h.left.vertexCoverNum_le (Set.toFinite _).encard_lt_top.ne
  exact (Nat.cast_le.mpr hle).trans h.right

/-! ### Edge pricing and Bar-Yehuda–Even 2-approximation -/

/-- **Weak duality** between edge pricing (weighted edge packing) and fractional vertex cover:
if nonnegative edge prices `y` sum to at most `w v` at every vertex `v`, then the total edge price
is at most `∑ᶠ v, w v * x v` for every fractional vertex cover `x`. -/
theorem finsum_edge_le_finsum_weight_mul [Finite V] {w : V → ℝ} {x : V → ℝ}
    (hx : x ∈ G.fractionalVertexCovers) {y : Sym2 V → ℝ}
    (hy₀ : ∀ e ∈ G.edgeSet, 0 ≤ y e)
    (hy : ∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v) :
    ∑ᶠ e ∈ G.edgeSet, y e ≤ ∑ᶠ v, w v * x v := by
  classical
  have := Fintype.ofFinite V
  have hfc := (mem_fractionalVertexCovers_iff_isFractionalCover (G := G)).mp hx
  rw [finsum_edgeSet_eq_sum, ← biUnion_incidenceFinset_eq_edgeFinset, finsum_eq_sum_of_fintype]
  refine hfc.sum_le_sum_mul (fun e he ↦ ?_) (fun v ↦ ?_)
  · rw [biUnion_incidenceFinset_eq_edgeFinset, mem_edgeFinset] at he
    exact hy₀ e he
  · simpa only [finsum_incidenceSet_eq_sum] using hy v

/-- Weak duality against vertex covers: the total price of a feasible nonnegative edge pricing is
at most the weight of every vertex cover `C`. -/
theorem finsum_edge_le_finsum_weight_of_isVertexCover [Finite V] {w : V → ℝ} {C : Set V}
    (hC : G.IsVertexCover C) {y : Sym2 V → ℝ} (hy₀ : ∀ e ∈ G.edgeSet, 0 ≤ y e)
    (hy : ∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v) :
    ∑ᶠ e ∈ G.edgeSet, y e ≤ ∑ᶠ v ∈ C, w v := by
  rw [← finsum_mul_indicator_one C w]
  exact finsum_edge_le_finsum_weight_mul
    (indicator_one_mem_fractionalVertexCovers_iff.mpr hC) hy₀ hy

/-- Double counting for edge pricing: for nonnegative edge prices `y`, the tight vertices (those
whose incident edge prices sum to `w v`) have total weight at most twice the sum of all edge
prices. -/
theorem finsum_tight_weight_le_two_mul_finsum_edge [Finite V] {w : V → ℝ} {y : Sym2 V → ℝ}
    (hy₀ : ∀ e ∈ G.edgeSet, 0 ≤ y e) :
    ∑ᶠ v ∈ {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v}, w v ≤ 2 * ∑ᶠ e ∈ G.edgeSet, y e := by
  classical
  have := Fintype.ofFinite V
  have htight := TauCeti.finsum_tight_cost_le_mul_sum (S := fun v ↦ G.incidenceFinset v)
    (c := w) (y := y) (f := 2)
    (fun e ↦ (card_le_card (monotone_filter_right _ fun _ _ hi ↦ hi.right)).trans
      (G.card_filter_mem_incidenceFinset_le_two e))
    (fun e he ↦ by
      rw [biUnion_incidenceFinset_eq_edgeFinset, mem_edgeFinset] at he
      exact hy₀ e he)
  simpa only [finsum_incidenceSet_eq_sum, finsum_edgeSet_eq_sum,
    ← biUnion_incidenceFinset_eq_edgeFinset, Nat.cast_ofNat] using htight

/-- **Edge pricing bound** (Bar-Yehuda and Even, `f = 2`): for nonnegative edge prices `y` summing
to at most `w v` at every vertex `v`, the tight vertices have total weight at most twice the weight
of every fractional vertex cover. -/
theorem finsum_tight_weight_le_two_mul_finsum_mul [Finite V] {w : V → ℝ} {x : V → ℝ}
    (hx : x ∈ G.fractionalVertexCovers) {y : Sym2 V → ℝ}
    (hy₀ : ∀ e ∈ G.edgeSet, 0 ≤ y e)
    (hy : ∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v) :
    ∑ᶠ v ∈ {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v}, w v ≤ 2 * ∑ᶠ v, w v * x v :=
  (finsum_tight_weight_le_two_mul_finsum_edge hy₀).trans <|
    mul_le_mul_of_nonneg_left (finsum_edge_le_finsum_weight_mul hx hy₀ hy) (by norm_num)

/-- For nonnegative edge prices `y` summing to at most `w v` at every vertex `v`, the tight
vertices have total weight at most twice the weight of every vertex cover `C`. -/
theorem finsum_tight_weight_le_two_mul_of_isVertexCover [Finite V] {w : V → ℝ} {C : Set V}
    (hC : G.IsVertexCover C) {y : Sym2 V → ℝ} (hy₀ : ∀ e ∈ G.edgeSet, 0 ≤ y e)
    (hy : ∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v) :
    ∑ᶠ v ∈ {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v}, w v ≤ 2 * ∑ᶠ v ∈ C, w v := by
  rw [← finsum_mul_indicator_one C w]
  exact finsum_tight_weight_le_two_mul_finsum_mul
    (indicator_one_mem_fractionalVertexCovers_iff.mpr hC) hy₀ hy

/-- The tight vertices of an edge pricing `y` form a vertex cover if and only if every edge of `G`
has a tight endpoint. -/
theorem isVertexCover_tight_iff (w : V → ℝ) (y : Sym2 V → ℝ) :
    G.IsVertexCover {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v} ↔
      ∀ e ∈ G.edgeSet, ∃ v ∈ e, ∑ᶠ e' ∈ G.incidenceSet v, y e' = w v := by
  rw [isVertexCover_iff_forall_mem_edgeSet]
  simp [and_comm]

variable (G) in
/-- **Bar-Yehuda–Even tight edge pricing**: for a finite graph and nonnegative vertex weights `w`,
there exist nonnegative edge prices `y` summing to at most `w v` at each vertex whose tight
vertices form a vertex cover of weight at most twice the total edge price (hence at most twice the
weight of every fractional and integral vertex cover). -/
theorem exists_edge_pricing_tight_isVertexCover [Finite V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ y : Sym2 V → ℝ, (∀ e, 0 ≤ y e) ∧
      (∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v) ∧
      G.IsVertexCover {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v} ∧
      ∑ᶠ v ∈ {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v}, w v ≤ 2 * ∑ᶠ e ∈ G.edgeSet, y e := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨y, hy₀, hy, hcover⟩ :=
    TauCeti.exists_pricing_tight_cover (S := fun v ↦ G.incidenceFinset v) hw
  have hy' : ∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v := fun v ↦ by
    simpa only [finsum_incidenceSet_eq_sum] using hy v
  refine ⟨y, hy₀, hy', ?_, finsum_tight_weight_le_two_mul_finsum_edge fun e _ ↦ hy₀ e⟩
  rw [isVertexCover_iff_incidenceFinset]
  intro u e he
  obtain ⟨v, hev, htv⟩ := hcover u e he
  exact ⟨v, by simpa only [Set.mem_ofPred_eq, finsum_incidenceSet_eq_sum] using htv, hev⟩

variable (G) in
/-- **Bar-Yehuda–Even 2-approximation** against all fractional vertex covers: for a finite graph
and nonnegative vertex weights `w`, there exists a vertex cover of weight at most twice the weight
of every fractional vertex cover. -/
theorem exists_isVertexCover_finsum_weight_le_two_mul [Finite V] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    ∃ C : Set V, G.IsVertexCover C ∧
      ∀ x ∈ G.fractionalVertexCovers, ∑ᶠ v ∈ C, w v ≤ 2 * ∑ᶠ v, w v * x v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C, hC, hbound⟩ := TauCeti.exists_cover_finsum_cost_le_mul
    (S := fun v ↦ G.incidenceFinset v) hw (G.card_filter_mem_incidenceFinset_le_two)
  refine ⟨C, (isVertexCover_iff_incidenceFinset (G := G)).mpr hC, fun x hx ↦ ?_⟩
  have hle := hbound x ((mem_fractionalVertexCovers_iff_isFractionalCover (G := G)).mp hx)
  simpa only [Nat.cast_ofNat, finsum_eq_sum_of_fintype] using hle

variable (G) in
/-- **Weighted vertex cover 2-approximation**: for a finite graph and nonnegative vertex weights
`w`, there exists a vertex cover of weight at most twice the weight of every vertex cover. -/
theorem exists_isVertexCover_finsum_weight_le_two_mul_isVertexCover [Finite V] {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    ∃ C : Set V, G.IsVertexCover C ∧
      ∀ D : Set V, G.IsVertexCover D → ∑ᶠ v ∈ C, w v ≤ 2 * ∑ᶠ v ∈ D, w v := by
  obtain ⟨C, hC, hle⟩ := G.exists_isVertexCover_finsum_weight_le_two_mul hw
  refine ⟨C, hC, fun D hD ↦ ?_⟩
  simpa only [finsum_mul_indicator_one] using
    hle (D.indicator 1) (indicator_one_mem_fractionalVertexCovers_iff.mpr hD)

/-! ### Complete-graph fractional optimum -/

/-- For a complete graph on `n ≥ 2` vertices with unit weights, every fractional vertex cover has
total weight at least `n / 2` (attained by the constant `1 / 2`), certified via weak duality by the
uniform edge pricing `1 / (n - 1)`. -/
theorem half_card_le_finsum_of_mem_fractionalVertexCovers_top [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {x : V → ℝ}
    (hx : x ∈ (⊤ : SimpleGraph V).fractionalVertexCovers) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ᶠ v, x v := by
  classical
  have hsub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  let y : Sym2 V → ℝ := fun _ ↦ 1 / ((Fintype.card V : ℝ) - 1)
  have hy₀ : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, 0 ≤ y e := fun _ _ ↦
    div_nonneg zero_le_one hsub_pos.le
  have hy : ∀ v : V, ∑ᶠ e ∈ (⊤ : SimpleGraph V).incidenceSet v, y e ≤ 1 := fun v ↦ by
    rw [finsum_incidenceSet_eq_sum, sum_const, card_incidenceFinset_eq_degree,
      complete_graph_degree, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_one]
    exact (mul_one_div_cancel hsub_pos.ne').le
  have hwd := finsum_edge_le_finsum_weight_mul (w := fun _ : V ↦ (1 : ℝ)) hx hy₀ hy
  have hedge : ∑ᶠ e ∈ (⊤ : SimpleGraph V).edgeSet, y e = (Fintype.card V : ℝ) / 2 := by
    rw [finsum_edgeSet_eq_sum, sum_const, card_edgeFinset_top_eq_card_choose_two, nsmul_eq_mul,
      Nat.cast_choose_two]
    field_simp [hsub_pos.ne']
  simpa only [hedge, one_mul] using hwd

end Main

/-! ### Sharpness checks -/

section Checks

/-- On the triangle `K₃` with unit weights, the fractional optimum is `3 / 2` (attained by
`1 / 2` everywhere), the integral vertex cover number is `2` (attained by `{0, 1}`), and LP
rounding selects all `3` vertices, attaining the exact factor `2` against the fractional optimum. -/
example :
    let G : SimpleGraph (Fin 3) := ⊤
    let x : Fin 3 → ℝ := fun _ ↦ 1 / 2
    x ∈ G.fractionalVertexCovers ∧
      (∑ᶠ v, x v = 3 / 2) ∧
      (∀ z ∈ G.fractionalVertexCovers, 3 / 2 ≤ ∑ᶠ v, z v) ∧
      G.vertexCoverNum = 2 ∧
      (∑ᶠ v ∈ {v | 1 / 2 ≤ x v}, (1 : ℝ) = 2 * ∑ᶠ v, 1 * x v) := by
  dsimp only
  refine ⟨const_half_mem_fractionalVertexCovers _, ?_, ?_, ?_, ?_⟩
  · simp [finsum_eq_sum_of_fintype]
    norm_num
  · intro z hz
    simpa using half_card_le_finsum_of_mem_fractionalVertexCovers_top (by simp) hz
  · simp [vertexCoverNum_top]
    rfl
  · have hset : ({_v : Fin 3 | (1 / 2 : ℝ) ≤ 1 / 2} : Set (Fin 3)) = Set.univ := by ext; simp
    rw [hset, finsum_mem_univ]
    simp [finsum_eq_sum_of_fintype]
    norm_num

/-- On the single edge `K₂` with unit weights, both LP rounding from `x = (1 / 2, 1 / 2)` and
Bar-Yehuda–Even pricing with `y = 1` select both vertices (weight `2`), attaining the exact factor
`2` against the optimal vertex cover `{0}` of weight `1`. -/
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let y : Sym2 (Fin 2) → ℝ := fun _ ↦ 1
    let C : Set (Fin 2) := {0}
    G.IsVertexCover C ∧
      x ∈ G.fractionalVertexCovers ∧
      (∑ᶠ v ∈ C, (1 : ℝ) = 1) ∧
      (∑ᶠ v ∈ {v | 1 / 2 ≤ x v}, (1 : ℝ) = 2 * ∑ᶠ v ∈ C, (1 : ℝ)) ∧
      (∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e = 1) ∧
      (∑ᶠ v ∈ {v | ∑ᶠ e ∈ G.incidenceSet v, y e = 1}, (1 : ℝ) = 2 * ∑ᶠ v ∈ C, (1 : ℝ)) := by
  dsimp only
  have hC : (⊤ : SimpleGraph (Fin 2)).IsVertexCover ({0} : Set (Fin 2)) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all
  have hsumC : ∑ᶠ v ∈ ({0} : Set (Fin 2)), (1 : ℝ) = 1 := by simp
  have htight : ∀ v : Fin 2, ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 2)).incidenceSet v, (1 : ℝ) = 1 := by
    intro v
    rw [finsum_incidenceSet_eq_sum, sum_const, card_incidenceFinset_eq_degree,
      complete_graph_degree]
    simp
  refine ⟨hC, const_half_mem_fractionalVertexCovers _, hsumC, ?_, htight, ?_⟩
  · have hset : ({_v : Fin 2 | (1 / 2 : ℝ) ≤ 1 / 2} : Set (Fin 2)) = Set.univ := by ext; simp
    rw [hset, finsum_mem_univ, hsumC]
    simp [finsum_eq_sum_of_fintype]
  · have hset : {v : Fin 2 | ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 2)).incidenceSet v, (1 : ℝ) = 1} =
        Set.univ := by ext v; simp [htight v]
    rw [hset, finsum_mem_univ, hsumC]
    simp [finsum_eq_sum_of_fintype]

/-- Sharpness of `hw : ∀ v, 0 ≤ w v`: with negative weight `w = -1` on one vertex without edges,
both LP rounding (`x = 1`) and the Bar-Yehuda–Even existence bound against all vertex covers
fail. -/
example :
    let G : SimpleGraph (Fin 1) := ⊥
    let w : Fin 1 → ℝ := fun _ ↦ -1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    x ∈ G.fractionalVertexCovers ∧
      ¬ (∑ᶠ v ∈ {v | 1 / 2 ≤ x v}, w v ≤ 2 * ∑ᶠ v, w v * x v) ∧
      ¬ ∃ C : Set (Fin 1), G.IsVertexCover C ∧
        ∀ D : Set (Fin 1), G.IsVertexCover D → ∑ᶠ v ∈ C, w v ≤ 2 * ∑ᶠ v ∈ D, w v := by
  dsimp only
  refine ⟨mem_fractionalVertexCovers.mpr ⟨fun _ ↦ zero_le_one, fun _ _ h ↦ h.elim⟩, ?_, ?_⟩
  · have hset : ({_v : Fin 1 | (1 / 2 : ℝ) ≤ 1} : Set (Fin 1)) = Set.univ := by ext; norm_num
    rw [hset, finsum_mem_univ]
    simp [finsum_eq_sum_of_fintype]
  · rintro ⟨C, -, hle⟩
    have hD := hle Set.univ isVertexCover_univ
    rw [finsum_mem_univ] at hD
    have hDval : ∑ᶠ _ : Fin 1, (-1 : ℝ) = -1 := by simp [finsum_eq_sum_of_fintype]
    rw [hDval] at hD
    by_cases h0 : (0 : Fin 1) ∈ C
    · have hC : C = Set.univ := Set.eq_univ_of_forall fun v ↦ by fin_cases v; exact h0
      rw [hC, finsum_mem_univ, hDval] at hD
      linarith
    · have hC : C = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ by fin_cases v; exact h0 hv
      rw [hC] at hD
      simp only [finsum_mem_empty] at hD
      linarith

/-- Sharpness of the pricing feasibility bound `∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v`:
on `K₂` with weights `(10, 1)` and edge price `10`, vertex `0` is tight while vertex `1` is
overpaid, so the tight weight `10` exceeds `2 * 1 = 2` for the vertex cover `{1}`. -/
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → ℝ := ![10, 1]
    let y : Sym2 (Fin 2) → ℝ := fun _ ↦ 10
    (∀ e ∈ G.edgeSet, 0 ≤ y e) ∧
      G.IsVertexCover ({1} : Set (Fin 2)) ∧
      ¬ (∑ᶠ v ∈ {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v}, w v ≤
        2 * ∑ᶠ v ∈ ({1} : Set (Fin 2)), w v) := by
  dsimp only
  have hinc (v : Fin 2) : ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 2)).incidenceSet v, (10 : ℝ) = 10 := by
    rw [finsum_incidenceSet_eq_sum, sum_const, card_incidenceFinset_eq_degree,
      complete_graph_degree]
    simp
  refine ⟨fun _ _ ↦ by norm_num, fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp_all, ?_⟩
  have htight : {v : Fin 2 | ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 2)).incidenceSet v, (10 : ℝ) =
      (![10, 1] : Fin 2 → ℝ) v} = {0} := by
    ext v
    fin_cases v <;> simp [hinc]
  rw [htight]
  simp only [finsum_mem_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- Sharpness of `hy₀ : ∀ e ∈ G.edgeSet, 0 ≤ y e`: on `K₂` with `w = (-1, 0)`, `y = -1`, and
`x = (2, 2)`, weak duality, tight-vertex double counting, and the pricing bound all fail. -/
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → ℝ := ![-1, 0]
    let y : Sym2 (Fin 2) → ℝ := fun _ ↦ -1
    let x : Fin 2 → ℝ := fun _ ↦ 2
    x ∈ G.fractionalVertexCovers ∧
      (∀ v, ∑ᶠ e ∈ G.incidenceSet v, y e ≤ w v) ∧
      ¬ (∑ᶠ e ∈ G.edgeSet, y e ≤ ∑ᶠ v, w v * x v) ∧
      ¬ (∑ᶠ v ∈ {v | ∑ᶠ e ∈ G.incidenceSet v, y e = w v}, w v ≤ 2 * ∑ᶠ e ∈ G.edgeSet, y e) := by
  dsimp only
  have hinc (v : Fin 2) : ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 2)).incidenceSet v, (-1 : ℝ) = -1 := by
    rw [finsum_incidenceSet_eq_sum, sum_const, card_incidenceFinset_eq_degree,
      complete_graph_degree]
    simp
  have hedge : ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet, (-1 : ℝ) = -1 := by
    rw [finsum_edgeSet_eq_sum, sum_const, card_edgeFinset_top_eq_card_choose_two]
    simp
  have htight : {v : Fin 2 | ∑ᶠ e ∈ (⊤ : SimpleGraph (Fin 2)).incidenceSet v, (-1 : ℝ) =
      (![-1, 0] : Fin 2 → ℝ) v} = {0} := by
    ext v
    fin_cases v <;> simp [hinc]
  refine ⟨mem_fractionalVertexCovers.mpr ⟨fun _ ↦ by norm_num, fun _ _ _ ↦ by norm_num⟩,
    fun v ↦ by fin_cases v <;> simp [hinc], ?_, ?_⟩
  · rw [hedge, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    simp
  · rw [htight, hedge, finsum_mem_singleton]
    simp

/-- Sharpness of `2 ≤ Fintype.card V` in `half_card_le_finsum_of_mem_fractionalVertexCovers_top`:
on `Fin 1`, `⊤` has no edges, so `x = 0` is a fractional vertex cover of weight `0 < 1 / 2`. -/
example :
    (0 : Fin 1 → ℝ) ∈ (⊤ : SimpleGraph (Fin 1)).fractionalVertexCovers ∧
      ¬ ((Fintype.card (Fin 1) : ℝ) / 2 ≤ ∑ᶠ v : Fin 1, (0 : Fin 1 → ℝ) v) := by
  refine ⟨mem_fractionalVertexCovers.mpr ⟨fun _ ↦ le_rfl, fun u v huv ↦ ?_⟩, ?_⟩
  · exact (huv.ne (Subsingleton.elim u v)).elim
  · simp [finsum_eq_sum_of_fintype]

/-- Sharpness of the non-strict threshold `1 / 2 ≤ x v`: on `K₂` with `x = (1 / 2, 1 / 2)`,
the strictly rounded set `{v | 1 / 2 < x v}` is empty and fails to be a vertex cover. -/
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    x ∈ G.fractionalVertexCovers ∧ ¬ G.IsVertexCover {v | 1 / 2 < x v} := by
  dsimp only
  refine ⟨const_half_mem_fractionalVertexCovers _, fun h ↦ ?_⟩
  have h01 := h (v := (0 : Fin 2)) (w := (1 : Fin 2)) (by decide)
  simp at h01

/-- Sharpness of `[Finite V]` for the `finsum` LP rounding bound: on `ℕ` without edges, with
`w = 1`, `x 0 = 1 / 2`, and `x (n + 1) = 1 / 4`, the rounded set `{0}` has `finsum` weight `1`,
while `v ↦ w v * x v` has infinite support so `∑ᶠ v, w v * x v = 0`. -/
example :
    let G : SimpleGraph ℕ := ⊥
    let w : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 2 else 1 / 4
    x ∈ G.fractionalVertexCovers ∧
      (∀ v, 0 ≤ w v) ∧
      ¬ (∑ᶠ v ∈ {v | 1 / 2 ≤ x v}, w v ≤ 2 * ∑ᶠ v, w v * x v) := by
  dsimp only
  refine ⟨mem_fractionalVertexCovers.mpr ⟨fun n ↦ by split_ifs <;> norm_num, fun _ _ h ↦ h.elim⟩,
    fun _ ↦ zero_le_one, ?_⟩
  have hset : {n : ℕ | (1 / 2 : ℝ) ≤ if n = 0 then 1 / 2 else 1 / 4} = {0} := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
      norm_num
  have hinf : (Function.support fun n : ℕ ↦ (1 : ℝ) * if n = 0 then 1 / 2 else 1 / 4).Infinite := by
    have hsupp : (Function.support fun n : ℕ ↦ (1 : ℝ) * if n = 0 then 1 / 2 else 1 / 4) =
        Set.univ := by
      ext n
      by_cases hn : n = 0 <;> simp [hn]
    rw [hsupp]
    exact Set.infinite_univ
  rw [hset, finsum_mem_singleton, finsum_of_infinite_support hinf]
  norm_num

end Checks

end SimpleGraph
