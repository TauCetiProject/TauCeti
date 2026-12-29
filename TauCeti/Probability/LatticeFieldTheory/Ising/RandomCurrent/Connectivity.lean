/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Probability.LatticeFieldTheory.Ising.RandomCurrent.Representation

import TauCeti.Algebra.BigOperators.Finset.SymmDiff
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Sources of currents and connected components

Let `G` be a graph on the finite set `V` of sites. A current that is carried by the edges of `G` has
an even number of sources in every connected component of `G`, and every set `D` with an even number
of points in every connected component is the set of sources of such a current. For the graph of the
positive couplings of a ferromagnetic `J` this decides when the sum `Z_D` of the weights of the
currents with sources `D` is positive, that is, when the correlation `⟨σ_D⟩` is positive.

## Main declarations

* `TauCeti.LatticeFieldTheory.currentGraph n`: the graph of the edges that carry current.
* `even_card_filter_sources`, `exists_sources_eq_of_even`: the two implications for a graph `G`.
* `even_card_sources`: a current has an even number of sources. So `Z_D = 0` if `D` has an odd
  number of points (`sourcePartitionFunction_eq_zero_of_odd`), and in particular if `D` is a single
  site (`sourcePartitionFunction_singleton`).
* `exists_mem_sources_reachable`: a current connects each of its sources to another one. So a
  current with sources `{x} ∆ {y}` joins `x` to `y` (`reachable_of_sources_eq`), and a current
  admits a subcurrent with these sources exactly when it joins `x` to `y`
  (`mem_subcurrentEvent_symmDiff_iff`).
* `exists_boundary_edge_of_reachable`: a path in a current from a site of `Λ` to a site off `Λ`
  leaves `Λ` through a pair `{u, v}` after a path inside `Λ`.
* `sourcePartitionFunction_pos_iff`: `0 < Z_D` exactly when `D` has an even number of points in
  every connected component of the graph of the positive couplings.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Section 3.
-/

public section

noncomputable section

open Finset
open scoped symmDiff

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} {G : SimpleGraph V}

/-- The signs that are `-1` on a connected component `K` of a graph and `1` elsewhere. -/
private def componentSign [DecidableEq G.ConnectedComponent] (K : G.ConnectedComponent) (x : V) :
    ℤˣ :=
  if G.connectedComponentMk x = K then -1 else 1

/-- A finite set has an even number of points in `K` exactly when the product of the signs of `K`
over it is `1`. -/
private theorem prod_componentSign_eq_one_iff [DecidableEq G.ConnectedComponent]
    (D : Finset V) (K : G.ConnectedComponent) :
    ∏ x ∈ D, componentSign K x = 1 ↔ Even #{x ∈ D | G.connectedComponentMk x = K} := by
  simp only [componentSign, prod_ite, prod_const, one_pow, mul_one]
  exact neg_one_pow_eq_one_iff_even (by decide)

/-- The graph of the edges that carry current. -/
def currentGraph (n : Current V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ he : ¬ e.IsDiag, n ⟨e, he⟩ ≠ 0}

@[simp]
theorem mem_edgeSet_currentGraph {n : Current V} (e : Edge V) :
    e.val ∈ (currentGraph n).edgeSet ↔ n e ≠ 0 := by
  rw [currentGraph, SimpleGraph.edgeSet_fromEdgeSet]
  simp [e.property]

/-- Two sites are adjacent in `currentGraph n` exactly when they are distinct and `n` is nonzero on
the edge between them. -/
@[simp]
theorem currentGraph_adj {n : Current V} {x y : V} :
    (currentGraph n).Adj x y ↔ ∃ h : ¬ s(x, y).IsDiag, n ⟨s(x, y), h⟩ ≠ 0 := by
  rw [← SimpleGraph.mem_edgeSet]
  exact ⟨fun h ↦ ⟨(currentGraph n).not_isDiag_of_mem_edgeSet h,
    (mem_edgeSet_currentGraph ⟨_, _⟩).1 h⟩, fun ⟨h, hn⟩ ↦ (mem_edgeSet_currentGraph ⟨_, h⟩).2 hn⟩

/-- The graph of the edges that carry current is monotone in the current. -/
theorem currentGraph_mono : Monotone (currentGraph : Current V → SimpleGraph V) := by
  intro m n h x y hxy
  obtain ⟨hd, hne⟩ := currentGraph_adj.1 hxy
  exact currentGraph_adj.2 ⟨hd, fun h₀ ↦ hne (Nat.le_zero.1 ((h _).trans_eq h₀))⟩

/-- If a current carries a path from `o ∈ Λ` to `y ∉ Λ`, the path leaves `Λ` through a pair
`{u, v}` such that the part of the current inside `Λ` already joins `o` to `u`. -/
theorem exists_boundary_edge_of_reachable {N : Current V} {Λ : Finset V} {o y : V} (ho : o ∈ Λ)
    (hy : y ∉ Λ) (h : (currentGraph N).Reachable o y) :
    ∃ u ∈ Λ, ∃ v ∉ Λ, ∃ huv : ¬ s(u, v).IsDiag, N ⟨s(u, v), huv⟩ ≠ 0 ∧
      (currentGraph ((Subtype.val ⁻¹' (Λ.sym2 : Set (Sym2 V))).indicator N)).Reachable o u := by
  set N' : Current V := (Subtype.val ⁻¹' (Λ.sym2 : Set (Sym2 V))).indicator N with hN'
  have hmem {x : V} (hx : (currentGraph N').Reachable o x) : x ∈ Λ := by
    by_contra hxΛ
    obtain ⟨p⟩ := hx
    obtain ⟨d, -, -, hd⟩ := p.exists_boundary_dart (Λ : Set V) ho hxΛ
    obtain ⟨he, hne⟩ := currentGraph_adj.1 d.adj
    have hs : s(d.fst, d.snd) ∉ (Λ.sym2 : Set (Sym2 V)) := fun hs ↦
      hd (mk_mem_sym2_iff.1 (mem_coe.1 hs)).2
    exact hne (Set.indicator_of_notMem (s := Subtype.val ⁻¹' _) hs N)
  obtain ⟨p⟩ := h
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart {x | (currentGraph N').Reachable o x}
    (SimpleGraph.Reachable.refl o) fun hy' ↦ hy (hmem hy')
  obtain ⟨he, hne⟩ := currentGraph_adj.1 d.adj
  refine ⟨d.fst, hmem hd₁, d.snd, fun hv ↦ hd₂ ?_, he, hne, hd₁⟩
  refine SimpleGraph.Reachable.trans hd₁ (SimpleGraph.Adj.reachable (currentGraph_adj.2 ⟨he, ?_⟩))
  rwa [hN', Set.indicator_of_mem]
  exact mem_coe.2 (mk_mem_sym2_iff.2 ⟨hmem hd₁, hv⟩)

variable [Fintype V] [DecidableEq V]

/-- A current carried by the edges of a graph has an even number of sources in every connected
component. -/
theorem even_card_filter_sources [DecidableEq G.ConnectedComponent] {n : Current V}
    (hn : ∀ e, n e ≠ 0 → e.val ∈ G.edgeSet)
    (K : G.ConnectedComponent) : Even #{x ∈ sources n | G.connectedComponentMk x = K} := by
  rw [← prod_componentSign_eq_one_iff]
  refine prod_sources_eq_one fun x y hxy h ↦ ?_
  have hadj : G.Adj x y := by simpa using hn _ h
  rw [componentSign, componentSign, SimpleGraph.ConnectedComponent.sound hadj.reachable]

/-- A current has an even number of sources. -/
theorem even_card_sources (n : Current V) : Even #(sources n) := by
  have h : ∏ x ∈ sources n, (-1 : ℤˣ) = 1 := prod_sources_eq_one fun _ _ _ _ ↦ rfl
  rwa [prod_const, neg_one_pow_eq_one_iff_even (by decide)] at h

/-- A current connects each of its sources to another one by a path of edges that carry current. -/
theorem exists_mem_sources_reachable {n : Current V} {x : V} (hx : x ∈ sources n) :
    ∃ y ∈ sources n, y ≠ x ∧ (currentGraph n).Reachable x y := by
  classical
  exact SimpleGraph.exists_mem_ne_reachable hx
    (even_card_filter_sources (fun e ↦ (mem_edgeSet_currentGraph e).2) _)

/-- A current with sources `{x} ∆ {y}` joins `x` to `y`. -/
theorem reachable_of_sources_eq {n : Current V} {x y : V} (h : sources n = {x} ∆ {y}) :
    (currentGraph n).Reachable x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact .refl x
  obtain ⟨z, hz, hzx, hr⟩ := exists_mem_sources_reachable (n := n) (x := x)
    (by simp [h, mem_symmDiff, hxy])
  have hzy : z = y := by
    rw [h] at hz
    simp only [mem_symmDiff, mem_singleton] at hz
    tauto
  exact hzy ▸ hr

/-- Two points joined by a walk of a graph are the sources of a current carried by its edges. -/
private theorem exists_sources_eq_of_walk {x y : V} (w : G.Walk x y) :
    ∃ n : Current V, sources n = {x} ∆ {y} ∧ ∀ e, n e ≠ 0 → e.val ∈ G.edgeSet := by
  induction w with
  | nil => exact ⟨0, by simp, by simp⟩
  | @cons x z y h _ ih =>
    obtain ⟨n, hn, hG⟩ := ih
    have hxz : ¬ s(x, z).IsDiag := by simpa using h.ne
    refine ⟨Pi.single ⟨s(x, z), hxz⟩ 1 + n, ?_, fun e he ↦ ?_⟩
    · have hpair : ({x, z} : Finset V) = {x} ∆ {z} := by
        ext a
        have := h.ne
        grind [mem_symmDiff]
      rw [sources_add, sources_single, hn, hpair, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    · by_cases hexz : e = ⟨s(x, z), hxz⟩
      · rw [hexz]
        exact h
      · exact hG e (by simpa [hexz] using he)

/-- A current admits a subcurrent with sources `{x} ∆ {y}` exactly when it joins `x` to `y`. -/
theorem mem_subcurrentEvent_symmDiff_iff {n : Current V} {x y : V} :
    n ∈ subcurrentEvent ({x} ∆ {y}) ↔ (currentGraph n).Reachable x y := by
  rw [mem_subcurrentEvent]
  refine ⟨fun ⟨m, hmn, hm⟩ ↦ (reachable_of_sources_eq hm).mono (currentGraph_mono hmn),
    fun ⟨w⟩ ↦ ?_⟩
  obtain ⟨m, hm, hmG⟩ := exists_sources_eq_of_walk w
  -- the parities of `m` have the same sources and lie below `n`
  refine ⟨fun e ↦ m e % 2, fun e ↦ ?_, ?_⟩
  · by_cases he : m e = 0
    · simp [he]
    · have h₁ := (mem_edgeSet_currentGraph e).1 (hmG e he)
      have h₂ := Nat.mod_lt (m e) two_pos
      exact (Nat.le_of_lt_succ h₂).trans (Nat.one_le_iff_ne_zero.2 h₁)
  · rw [← hm]
    ext z
    simp only [mem_sources, Nat.odd_iff]
    rw [← sum_nat_mod]

/-- A set with an even number of points in every connected component of a graph is the set of
sources of a current carried by the edges of the graph. -/
theorem exists_sources_eq_of_even [DecidableEq G.ConnectedComponent] (D : Finset V)
    (hD : ∀ K : G.ConnectedComponent, Even #{x ∈ D | G.connectedComponentMk x = K}) :
    ∃ n : Current V, sources n = D ∧ ∀ e, n e ≠ 0 → e.val ∈ G.edgeSet := by
  induction D using Finset.strongInduction with
  | H D ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp, by simp⟩
    -- pair `x` with another point `y` of `D` in its component, and join them by a walk
    obtain ⟨y, hy, hyx, ⟨p⟩⟩ := SimpleGraph.exists_mem_ne_reachable hx (hD _)
    obtain ⟨m, hm, hmG⟩ := exists_sources_eq_of_walk p
    have hlt : D ∆ sources m ⊂ D := by
      rw [hm, ssubset_iff_of_subset]
      · exact ⟨x, hx, by simp [mem_symmDiff, hx, hyx.symm]⟩
      · intro a ha
        grind [mem_symmDiff]
    obtain ⟨n, hn, hnG⟩ := ih _ hlt fun K ↦ by
      rw [← prod_componentSign_eq_one_iff, prod_symmDiff _ fun _ _ ↦ Int.units_sq _,
        (prod_componentSign_eq_one_iff _ _).2 (hD K),
        (prod_componentSign_eq_one_iff _ _).2 (even_card_filter_sources hmG K), one_mul]
    refine ⟨n + m, by rw [sources_add, hn, symmDiff_symmDiff_cancel_right], fun e he ↦ ?_⟩
    by_cases hne : n e = 0
    · exact hmG e (by simpa [hne] using he)
    · exact hnG e hne

open scoped Classical in
/-- **Positivity of the sums over currents.** For a ferromagnetic coupling `J`, the sum `Z_D` of the
weights of the currents with sources `D` is positive exactly when `D` has an even number of points
in every connected component of the graph of the pairs `{x, y}` with `J_{xy} > 0`. -/
theorem sourcePartitionFunction_pos_iff {J : Sym2 V → ℝ} (hJ : ∀ e : Edge V, 0 ≤ J e)
    {D : Finset V} :
    0 < sourcePartitionFunction J D ↔
      ∀ K : (SimpleGraph.fromEdgeSet {e | 0 < J e}).ConnectedComponent,
        Even #{x ∈ D | (SimpleGraph.fromEdgeSet {e | 0 < J e}).connectedComponentMk x = K} := by
  have hedge (e : Edge V) :
      e.val ∈ (SimpleGraph.fromEdgeSet {e | 0 < J e}).edgeSet ↔ 0 < J e := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    simp [e.property]
  rw [sourcePartitionFunction_pos_iff_exists hJ]
  simp only [currentWeight_pos_iff hJ, ← hedge]
  exact ⟨fun ⟨n, hn, h⟩ K ↦ hn ▸ even_card_filter_sources h K, exists_sources_eq_of_even D⟩

/-- The sum `Z_D` is `0` if `D` has an odd number of points: no current has an odd number of
sources. -/
theorem sourcePartitionFunction_eq_zero_of_odd {J : Sym2 V → ℝ} {D : Finset V} (hD : Odd #D) :
    sourcePartitionFunction J D = 0 := by
  rw [sourcePartitionFunction_def]
  refine (tsum_congr fun n ↦ ite_eq_right ?_).trans tsum_zero
  rintro rfl
  exact Nat.not_even_iff_odd.2 hD (even_card_sources n)

/-- A single site is not the set of sources of a current, so `Z_{x} = 0`. -/
@[simp]
theorem sourcePartitionFunction_singleton (J : Sym2 V → ℝ) (x : V) :
    sourcePartitionFunction J {x} = 0 :=
  sourcePartitionFunction_eq_zero_of_odd (by simp)

end TauCeti.LatticeFieldTheory
