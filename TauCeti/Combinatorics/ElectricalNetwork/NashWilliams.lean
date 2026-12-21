/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Flow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Sym.Sym2.Card

/-!
# The Nash-Williams inequality

A cutset between `a` and `z` is a finite set of unordered pairs of vertices that contains an edge
of every walk from `a` to `z` in the graph of the network. A unit flow from `a` to `z` carries a
total current of at least `1` across every cutset: the vertices that `a` reaches without the pairs
of the cutset contain `a` and not `z`, and only pairs of the cutset leave this set with nonzero
flow. Over ordered pairs, where each pair of the cutset appears in both orientations, this reads
`2 ≤ ∑ x, ∑ y with s(x, y) ∈ Π, |θ x y|`.

By the Cauchy-Schwarz inequality the energy of the flow across a cutset `Π` is then at least
`(∑ e ∈ Π, c e)⁻¹`. For pairwise disjoint cutsets these energies add up to at most the energy of
the flow. Applied to the unit current, whose energy is the effective resistance, this gives the
**Nash-Williams inequality** `∑ k, (∑ e ∈ Π k, c e)⁻¹ ≤ R(a ↔ z)`.

## Main statements

* `TauCeti.ElectricalNetwork.exists_mem_edges_of_cond_pos_start`,
  `TauCeti.ElectricalNetwork.exists_mem_edges_of_cond_pos_end`: the edges of positive conductance
  at either terminal form a cutset.
* `TauCeti.ElectricalNetwork.IsUnitFlow.two_le_sum_sum_abs`: the cut estimate.
* `TauCeti.ElectricalNetwork.IsUnitFlow.inv_sum_edgeCond_le`: the energy of a unit flow across a
  cutset is at least the inverse of its total conductance.
* `TauCeti.ElectricalNetwork.IsUnitFlow.sum_inv_le_flowEnergy`: the Nash-Williams inequality for
  an arbitrary unit flow.
* `TauCeti.ElectricalNetwork.sum_inv_le_effResistance`: **the Nash-Williams inequality**.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Lemma 9.15 and Proposition 9.16.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §2.5, the Nash-Williams Inequality (2.13).
-/

public section

open Finset Function

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ElectricalNetwork V} {a z : V}
  {θ : V → V → ℝ} {cut : Finset (Sym2 V)}

omit [Fintype V] [DecidableEq V] in
/-- The edges of positive conductance at the start form a cutset: a walk from `a` to `z ≠ a`
contains an edge of every set of unordered pairs that contains each edge of positive conductance
at `a`. -/
theorem exists_mem_edges_of_cond_pos_start (h : a ≠ z)
    (hcut : ∀ y, 0 < N.cond a y → s(a, y) ∈ cut) (p : N.graph.Walk a z) :
    ∃ e ∈ p.edges, e ∈ cut :=
  have hp := p.not_nil_of_ne h
  ⟨_, p.mk_start_snd_mem_edges hp, hcut _ (N.cond_pos_of_adj (p.adj_snd hp))⟩

omit [Fintype V] [DecidableEq V] in
/-- The edges of positive conductance at the end form a cutset: a walk from `a` to `z ≠ a`
contains an edge of every set of unordered pairs that contains each edge of positive conductance
at `z`. -/
theorem exists_mem_edges_of_cond_pos_end (h : a ≠ z)
    (hcut : ∀ y, 0 < N.cond y z → s(y, z) ∈ cut) (p : N.graph.Walk a z) :
    ∃ e ∈ p.edges, e ∈ cut :=
  have hp := p.not_nil_of_ne h
  ⟨_, p.mk_penultimate_end_mem_edges hp, hcut _ (N.cond_pos_of_adj (p.adj_penultimate hp))⟩

/-- **The cut estimate**: a unit flow from `a` to `z` carries a total current of at least `1`
across every set of unordered pairs that contains an edge of every walk from `a` to `z`. The sum
runs over ordered pairs, so each pair of the set appears in both orientations and the bound
is `2`. -/
theorem IsUnitFlow.two_le_sum_sum_abs (hθ : N.IsUnitFlow a z θ)
    (hcut : ∀ p : N.graph.Walk a z, ∃ e ∈ p.edges, e ∈ cut) :
    2 ≤ ∑ x, ∑ y with s(x, y) ∈ cut, |θ x y| := by
  classical
  set G := N.graph.deleteEdges (cut : Set (Sym2 V))
  -- The indicator of the set of vertices that `a` reaches without the pairs of `cut`.
  set f : V → ℝ := fun v => if G.Reachable a v then 1 else 0
  have hz : ¬G.Reachable a z := by
    rintro ⟨p⟩
    obtain ⟨e, he, hec⟩ := hcut (p.mapLe (N.graph.deleteEdges_le _))
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_deleteEdges] at this
    exact this.2 hec
  have hterm (x y : V) : θ x y * (f x - f y) ≤ if s(x, y) ∈ cut then |θ x y| else 0 := by
    split_ifs with hxy
    · have hf : |f x - f y| ≤ 1 := by simp only [f]; split_ifs <;> norm_num
      calc θ x y * (f x - f y) ≤ |θ x y * (f x - f y)| := le_abs_self _
        _ = |θ x y| * |f x - f y| := abs_mul _ _
        _ ≤ |θ x y| := mul_le_of_le_one_right (abs_nonneg _) hf
    -- A pair outside `cut` with nonzero flow is an edge of `G`, so `f` agrees at its ends.
    by_cases hθ0 : θ x y = 0
    · simp [hθ0]
    rcases eq_or_ne x y with rfl | hne
    · simp
    have hc : 0 < N.cond x y := (N.nonneg x y).lt_of_ne' fun hc => hθ0 (hθ.support x y hc)
    have hadj : G.Adj x y := SimpleGraph.deleteEdges_adj.2 ⟨N.graph_adj.2 ⟨hne, hc⟩, hxy⟩
    have hiff : G.Reachable a x ↔ G.Reachable a y :=
      ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.reachable.symm⟩
    simp [f, hiff]
  have h2 := hθ.sum_mul_sub f
  simp only [f, SimpleGraph.Reachable.rfl, ite_true, hz, ite_false, sub_zero, mul_one] at h2
  rw [← h2]
  exact sum_le_sum fun x _ => by rw [sum_filter]; exact sum_le_sum fun y _ => hterm x y

/-- The conductances of the ordered pairs over a set of unordered pairs add up to at most twice
its total conductance. -/
private theorem sum_cond_le_two_mul_sum_edgeCond (N : ElectricalNetwork V)
    (cut : Finset (Sym2 V)) :
    ∑ p : V × V with s(p.1, p.2) ∈ cut, N.cond p.1 p.2 ≤ 2 * ∑ e ∈ cut, N.edgeCond e := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2)) (t := cut)
    fun p hp => (mem_filter.1 hp).2, mul_sum]
  refine sum_le_sum fun e _ => ?_
  calc ∑ p ∈ {p : V × V | s(p.1, p.2) ∈ cut} with s(p.1, p.2) = e, N.cond p.1 p.2
      = ∑ p ∈ {p : V × V | s(p.1, p.2) ∈ cut} with s(p.1, p.2) = e, N.edgeCond e :=
        sum_congr rfl fun p hp => by rw [← (mem_filter.1 hp).2, edgeCond_mk]
    _ ≤ ∑ p : V × V with s(p.1, p.2) = e, N.edgeCond e :=
        sum_le_sum_of_subset_of_nonneg (fun p hp => by simp_all)
          fun _ _ _ => N.edgeCond_nonneg e
    _ ≤ 2 * N.edgeCond e := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        · exact N.edgeCond_nonneg e
        -- At most two ordered pairs lie over `e` (`Sym2.ncard_mk_fiber`).
        · have hfib : {p : V × V | s(p.1, p.2) = e} = Sym2.mk.uncurry ⁻¹' {e} :=
            Set.ext fun ⟨x, y⟩ => by simp
          rw [← Set.ncard_coe_finset]
          simp only [coe_filter, mem_univ, true_and]
          rw [hfib, Sym2.ncard_mk_fiber]
          split_ifs <;> norm_num

/-- The energy that a unit flow from `a` to `z` carries across a set of unordered pairs meeting
every walk from `a` to `z` is at least the inverse of the total conductance of the set. -/
theorem IsUnitFlow.inv_sum_edgeCond_le (hθ : N.IsUnitFlow a z θ)
    (hcut : ∀ p : N.graph.Walk a z, ∃ e ∈ p.edges, e ∈ cut) :
    (∑ e ∈ cut, N.edgeCond e)⁻¹ ≤ (∑ x, ∑ y with s(x, y) ∈ cut, θ x y ^ 2 / N.cond x y) / 2 := by
  have hprod (g : V → V → ℝ) :
      ∑ x, ∑ y with s(x, y) ∈ cut, g x y = ∑ p : V × V with s(p.1, p.2) ∈ cut, g p.1 p.2 := by
    simp only [sum_filter, Fintype.sum_prod_type]
  have hA := hθ.two_le_sum_sum_abs hcut
  rw [hprod] at hA ⊢
  -- Cauchy-Schwarz: `(∑ |θ|) ^ 2 ≤ (∑ c) * ∑ θ ^ 2 / c` over the ordered pairs of `cut`.
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul {p : V × V | s(p.1, p.2) ∈ cut}
    (r := fun p => |θ p.1 p.2|) (fun p _ => N.nonneg p.1 p.2)
    (fun p _ => div_nonneg (sq_nonneg _) (N.nonneg p.1 p.2)) fun p _ => by
      by_cases hc : N.cond p.1 p.2 = 0
      · simp [hc, hθ.support _ _ hc]
      · rw [mul_div_cancel₀ _ hc, sq_abs]
  simp only [sq_abs] at hCS
  have hB := sum_cond_le_two_mul_sum_edgeCond N cut
  have hD : 0 ≤ ∑ p : V × V with s(p.1, p.2) ∈ cut, θ p.1 p.2 ^ 2 / N.cond p.1 p.2 :=
    sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (N.nonneg p.1 p.2)
  have hC := sum_nonneg fun e (_ : e ∈ cut) => N.edgeCond_nonneg e
  have hprod2 : 2 ≤ (∑ e ∈ cut, N.edgeCond e) *
      ∑ p : V × V with s(p.1, p.2) ∈ cut, θ p.1 p.2 ^ 2 / N.cond p.1 p.2 := by
    have := mul_le_mul_of_nonneg_right hB hD
    nlinarith
  have hCpos : 0 < ∑ e ∈ cut, N.edgeCond e := by
    rcases hC.eq_or_lt with h | h
    · rw [← h, zero_mul] at hprod2
      norm_num at hprod2
    · exact h
  rw [inv_le_iff_one_le_mul₀' hCpos]
  linarith

omit [DecidableEq V] in
/-- **The Nash-Williams inequality** for an arbitrary unit flow: if the sets `cuts k` of
unordered pairs are pairwise disjoint and each contains an edge of every walk from `a` to `z`,
then the sum of the inverses of their total conductances is at most the energy of every unit
flow from `a` to `z`. -/
theorem IsUnitFlow.sum_inv_le_flowEnergy (hθ : N.IsUnitFlow a z θ) {ι : Type*} [Fintype ι]
    (cuts : ι → Finset (Sym2 V)) (hdisj : Pairwise (Disjoint on cuts))
    (hcut : ∀ k (p : N.graph.Walk a z), ∃ e ∈ p.edges, e ∈ cuts k) :
    ∑ k, (∑ e ∈ cuts k, N.edgeCond e)⁻¹ ≤ N.flowEnergy θ := by
  classical
  refine (sum_le_sum fun k _ => hθ.inv_sum_edgeCond_le (hcut k)).trans ?_
  rw [flowEnergy_def, ← Finset.sum_div]
  gcongr
  -- Each ordered pair lies over at most one of the disjoint sets `cuts k`.
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  have hterm : 0 ≤ θ x y ^ 2 / N.cond x y := div_nonneg (sq_nonneg _) (N.nonneg x y)
  by_cases h : ∃ k, s(x, y) ∈ cuts k
  · obtain ⟨k, hk⟩ := h
    rw [sum_eq_single k (fun j _ hjk => by simp [disjoint_left.1 (hdisj hjk.symm) hk])
      (by simp)]
    simp [hk]
  · simp only [not_exists] at h
    simp [h, hterm]

/-- **The Nash-Williams inequality**: on a preconnected network, if the sets `cuts k` of
unordered pairs are pairwise disjoint and each contains an edge of every walk from `a` to `z`,
then the sum of the inverses of their total conductances is at most `R(a ↔ z)`. For `a = z` the
empty walk has no edge, so the family of sets is empty. -/
theorem sum_inv_le_effResistance (hN : N.graph.Preconnected) {ι : Type*} [Fintype ι]
    (cuts : ι → Finset (Sym2 V)) (hdisj : Pairwise (Disjoint on cuts))
    (hcut : ∀ k (p : N.graph.Walk a z), ∃ e ∈ p.edges, e ∈ cuts k) :
    ∑ k, (∑ e ∈ cuts k, N.edgeCond e)⁻¹ ≤ N.effResistance a z := by
  rcases eq_or_ne a z with rfl | ha
  · have : IsEmpty ι := ⟨fun k => by simpa using hcut k .nil⟩
    simp
  simpa using (N.isUnitFlow_current hN ha).sum_inv_le_flowEnergy cuts hdisj hcut

end TauCeti.ElectricalNetwork
