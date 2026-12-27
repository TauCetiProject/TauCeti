/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.BurtonPemantle
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# The transfer-current theorem on small networks

Probabilities that the weighted uniform spanning tree contains given edges, computed from transfer
currents by the transfer-current theorem.

* Unit complete graph on `n` vertices: an edge has probability `2/n`, two adjacent edges `3/n²` and
  two disjoint edges `4/n²`.
* Unit triangle: each edge has probability `2/3`, and two edges have probability
  `1/3 = (2/3)² - (-1/3)²`. The theorem needs distinct edges: for the edge `01` listed twice, with
  its two orientations, the determinant is `0` and not `2/3`. The tree avoids an edge with
  probability `1/3`, and contains `01` but not `12` with probability `1/3`. Negative correlation
  needs disjoint sets: `2/3` is not at most `(2/3)²`.
* Unit `K₄`, with `16` spanning trees: two adjacent edges have probability `3/16`, two disjoint
  edges `1/4`, the star at a vertex and a path of three edges `1/16`, and a triangle `0`.
* Weighted triangle with `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`: the edges `01` and `12`
  have probability `2/11`, the weight `2` of the tree `{01, 12}` over the total weight
  `3 + 2 + 6 = 11`, and the triangle has probability `0`. The edges `01`, `12` and `02` have
  probabilities `5/11`, `8/11` and `9/11`, whose sum is `2 = n - 1`.
* Triangle with a pendant edge: the bridge lies in every spanning tree, and is independent of the
  edge `01`.
* The empty network on two vertices: connectivity cannot be dropped, as for the empty family the
  probability is `0` and the determinant is `1`.
-/

public section

namespace TauCeti.Examples.ElectricalNetworkBurtonPemantle

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkTransferCurrent

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The transfer-current theorem for three distinct edges. -/
private theorem ust_real_mem_and_mem_and_mem {N : ElectricalNetwork V} (hN : N.graph.Connected)
    {e f g : V × V} (hef : s(e.1, e.2) ≠ s(f.1, f.2)) (heg : s(e.1, e.2) ≠ s(g.1, g.2))
    (hfg : s(f.1, f.2) ≠ s(g.1, g.2)) :
    N.ust.real {T | s(e.1, e.2) ∈ T ∧ s(f.1, f.2) ∈ T ∧ s(g.1, g.2) ∈ T} =
      (Matrix.of fun i j => N.transferCurrent (![e, f, g] i) (![e, f, g] j)).det := by
  have h := N.ust_real_forall_mem_eq_det hN (e := ![e, f, g]) fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  simpa [Fin.forall_fin_succ] using h

/-! ### Unit complete graphs -/

section Complete

/-- An edge of the unit complete graph on `n` vertices lies in the uniform spanning tree with
probability `2/n`. -/
theorem ust_complete_mem {a b : V} (hab : a ≠ b) :
    (⊤ : SimpleGraph V).unitNetwork.ust.real {T | s(a, b) ∈ T} = 2 / Fintype.card V := by
  rw [ust_real_mem _ (a, b), transferCurrent_complete_self hab]

/-- Two adjacent edges of the unit complete graph on `n` vertices lie in the uniform spanning tree
with probability `3/n²`, less than the product `4/n²` of their probabilities. -/
theorem ust_complete_adjacent {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (⊤ : SimpleGraph V).unitNetwork.ust.real {T | s(a, b) ∈ T ∧ s(a, c) ∈ T} =
      3 / (Fintype.card V : ℝ) ^ 2 := by
  rw [ust_real_mem_and_mem _ (e := (a, b)) (f := (a, c)) (by simp [hac, hbc]),
    ust_complete_mem hab, ust_complete_mem hac, transferCurrent_complete, transferCurrent_complete]
  simp only [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, ite_true, ite_false]
  ring

/-- Two disjoint edges of the unit complete graph on `n` vertices lie in the uniform spanning tree
with probability `4/n²`: the two events are independent. -/
theorem ust_complete_disjoint {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (⊤ : SimpleGraph V).unitNetwork.ust.real {T | s(a, b) ∈ T ∧ s(c, d) ∈ T} =
      4 / (Fintype.card V : ℝ) ^ 2 := by
  rw [ust_real_mem_and_mem _ (e := (a, b)) (f := (c, d)) (by simp [hac, had]),
    ust_complete_mem hab, ust_complete_mem hcd, transferCurrent_complete]
  simp only [hac.symm, had.symm, hbc.symm, hbd.symm, ite_false]
  ring

end Complete

/-! ### The unit triangle -/

/-- An edge of the unit triangle lies in the uniform spanning tree with probability `2/3`. -/
theorem ust_unitTriangle_zero_one : unitTriangle.ust.real {T | s(0, 1) ∈ T} = 2 / 3 := by
  rw [unitTriangle.ust_real_mem (0, 1), transferCurrent_unitTriangle_zero_one_zero_one]

/-- Two edges of the unit triangle lie in the uniform spanning tree with probability `1/3`. -/
theorem ust_unitTriangle_zero_one_one_two :
    unitTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T} = 1 / 3 := by
  rw [unitTriangle.ust_real_mem_and_mem (e := (0, 1)) (f := (1, 2)) (by decide),
    ust_real_mem, ust_real_mem, unitTriangle_eq_complete]
  norm_num [transferCurrent_complete]

/-- **Distinct edges are needed in the transfer-current theorem**: listing the edge `01` of the
unit triangle with both of its orientations gives a singular matrix, while the edge has
probability `2/3`. -/
theorem det_transferCurrent_unitTriangle_repeated :
    (Matrix.of fun i j => unitTriangle.transferCurrent
        ((![(0, 1), (1, 0)] : Fin 2 → Fin 3 × Fin 3) i)
        ((![(0, 1), (1, 0)] : Fin 2 → Fin 3 × Fin 3) j)).det = 0 := by
  norm_num [Matrix.det_fin_two, unitTriangle_eq_complete, transferCurrent_complete]

/-- The uniform spanning tree of the unit triangle avoids an edge with probability `1/3`. -/
theorem ust_unitTriangle_zero_one_notMem :
    unitTriangle.ust.real {T | s(0, 1) ∉ T} = 1 / 3 := by
  rw [unitTriangle.ust_real_notMem ⟨unitTriangle_preconnected⟩ (0, 1),
    transferCurrent_unitTriangle_zero_one_zero_one]
  norm_num

/-- **A mixed event**: the uniform spanning tree of the unit triangle contains `01` but not `12`
with probability `1/3`. The only such tree is `{01, 02}`. -/
theorem ust_unitTriangle_zero_one_mem_one_two_notMem :
    unitTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(1, 2) ∉ T} = 1 / 3 := by
  have h := unitTriangle.ust_real_forall_mem_iff_eq_det ⟨unitTriangle_preconnected⟩
    (e := ![(0, 1), (1, 2)]) (by decide) (· = 0)
  simp only [Fin.forall_fin_two] at h
  norm_num [Matrix.det_fin_two, unitTriangle_eq_complete, transferCurrent_complete] at h ⊢
  exact h

/-- **Disjointness is needed in the negative correlation of edge sets**: for `S₁ = S₂ = {01}` on the
unit triangle the inequality would say `2/3 ≤ (2/3)²`. -/
theorem not_ust_unitTriangle_union_subset_le :
    ¬unitTriangle.ust.real {T | ({s(0, 1)} ∪ {s(0, 1)} : Finset (Sym2 (Fin 3))) ⊆ T} ≤
      unitTriangle.ust.real {T | {s(0, 1)} ⊆ T} * unitTriangle.ust.real {T | {s(0, 1)} ⊆ T} := by
  simp only [Finset.union_self, Finset.singleton_subset_iff, ust_unitTriangle_zero_one]
  norm_num

/-! ### The unit `K₄` -/

/-- Two adjacent edges of the unit `K₄` lie in the uniform spanning tree with probability `3/16`:
three of the sixteen spanning trees contain both. -/
theorem ust_complete_fin_four_adjacent :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real {T | s(0, 1) ∈ T ∧ s(0, 2) ∈ T} = 3 / 16 := by
  rw [ust_complete_adjacent (by decide) (by decide) (by decide)]
  norm_num

/-- Two disjoint edges of the unit `K₄` lie in the uniform spanning tree with probability `1/4`:
the two events are independent. -/
theorem ust_complete_fin_four_disjoint :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real {T | s(0, 1) ∈ T ∧ s(2, 3) ∈ T} = 1 / 4 := by
  rw [ust_complete_disjoint (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  norm_num

/-- The uniform spanning tree of the unit `K₄` is the star at `0` with probability `1/16`. -/
theorem ust_complete_fin_four_star :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real
        {T | s(0, 1) ∈ T ∧ s(0, 2) ∈ T ∧ s(0, 3) ∈ T} = 1 / 16 := by
  rw [ust_real_mem_and_mem_and_mem (e := (0, 1)) (f := (0, 2)) (g := (0, 3)) (by simp)
    (by decide) (by decide) (by decide), Matrix.det_fin_three]
  norm_num [transferCurrent_complete]

/-- The uniform spanning tree of the unit `K₄` is the path `0, 1, 2, 3` with probability `1/16`. -/
theorem ust_complete_fin_four_path :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real
        {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T ∧ s(2, 3) ∈ T} = 1 / 16 := by
  rw [ust_real_mem_and_mem_and_mem (e := (0, 1)) (f := (1, 2)) (g := (2, 3)) (by simp)
    (by decide) (by decide) (by decide), Matrix.det_fin_three]
  norm_num [transferCurrent_complete]

/-- The edges of a triangle of the unit `K₄` form a cycle, and lie together in the uniform spanning
tree with probability `0`. -/
theorem ust_complete_fin_four_triangle :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.ust.real
        {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T ∧ s(0, 2) ∈ T} = 0 := by
  rw [ust_real_mem_and_mem_and_mem (e := (0, 1)) (f := (1, 2)) (g := (0, 2)) (by simp)
    (by decide) (by decide) (by decide), Matrix.det_fin_three]
  norm_num [transferCurrent_complete]

/-! ### The weighted triangle and the triangle with a pendant edge -/

/-- **The edge probabilities of the weighted triangle** are `5/11` for `01`, `8/11` for `12` and
`9/11` for `02`. -/
theorem ust_weightedTriangle_mem :
    weightedTriangle.ust.real {T | s(0, 1) ∈ T} = 5 / 11 ∧
      weightedTriangle.ust.real {T | s(1, 2) ∈ T} = 8 / 11 ∧
        weightedTriangle.ust.real {T | s(0, 2) ∈ T} = 9 / 11 := by
  rw [weightedTriangle.ust_real_mem (0, 1), weightedTriangle.ust_real_mem (1, 2),
    weightedTriangle.ust_real_mem (0, 2)]
  norm_num [transferCurrent_apply, voltage_weightedTriangle_zero_one,
    voltage_weightedTriangle_one_two, voltage_weightedTriangle_zero_two, weightedTriangle_cond]

/-- **Foster's theorem on the weighted triangle**: the edge probabilities `5/11`, `8/11` and `9/11`
add up to `2`, the number of edges of a spanning tree. -/
theorem sum_ust_weightedTriangle_mem :
    weightedTriangle.ust.real {T | s(0, 1) ∈ T} + weightedTriangle.ust.real {T | s(1, 2) ∈ T} +
      weightedTriangle.ust.real {T | s(0, 2) ∈ T} = 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := ust_weightedTriangle_mem
  rw [h₁, h₂, h₃]
  norm_num

/-- On the weighted triangle the edges `01` and `12` lie in the weighted uniform spanning tree with
probability `2/11`. -/
theorem ust_weightedTriangle_zero_one_one_two :
    weightedTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T} = 2 / 11 := by
  obtain ⟨h₁, h₂⟩ := transferCurrent_weightedTriangle_zero_one_one_two
  rw [ust_real_mem_and_mem _ (e := (0, 1)) (f := (1, 2)) (by decide), ust_real_mem, ust_real_mem,
    h₁, h₂]
  norm_num [transferCurrent_apply, voltage_weightedTriangle_zero_one,
    voltage_weightedTriangle_one_two, weightedTriangle_cond]

/-- The three edges of the weighted triangle form a cycle, and lie together in the weighted uniform
spanning tree with probability `0`. -/
theorem ust_weightedTriangle_cycle :
    weightedTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(1, 2) ∈ T ∧ s(0, 2) ∈ T} = 0 := by
  rw [ust_real_mem_and_mem_and_mem (e := (0, 1)) (f := (1, 2)) (g := (0, 2))
    ⟨weightedTriangle_preconnected⟩ (by decide) (by decide) (by decide), Matrix.det_fin_three]
  norm_num [transferCurrent_apply, voltage_weightedTriangle_zero_one,
    voltage_weightedTriangle_one_two, voltage_weightedTriangle_zero_two, weightedTriangle_cond]

/-- The bridge `23` of the triangle with a pendant edge lies in the uniform spanning tree with
probability `1`. -/
theorem ust_pendantTriangle_two_three :
    pendantTriangle.ust.real {T | s(2, 3) ∈ T} = 1 := by
  rw [pendantTriangle.ust_real_mem (2, 3), transferCurrent_pendantTriangle_two_three_two_three]

/-- On the triangle with a pendant edge, the edge `01` and the bridge `23` lie together in the
uniform spanning tree with probability `2/3`, the probability of `01` alone: disjoint edge sets can
be independent. -/
theorem ust_pendantTriangle_zero_one_two_three :
    pendantTriangle.ust.real {T | s(0, 1) ∈ T ∧ s(2, 3) ∈ T} = 2 / 3 ∧
      pendantTriangle.ust.real {T | s(0, 1) ∈ T} = 2 / 3 := by
  have h : pendantTriangle.ust.real {T | s(0, 1) ∈ T} = 2 / 3 := by
    rw [pendantTriangle.ust_real_mem (0, 1)]
    norm_num [transferCurrent_apply, voltage_pendantTriangle_zero_one, pendantTriangle_cond]
  refine ⟨?_, h⟩
  rw [pendantTriangle.ust_real_mem_and_mem (e := (0, 1)) (f := (2, 3)) (by decide), h,
    ust_pendantTriangle_two_three, transferCurrent_pendantTriangle_zero_one_two_three]
  norm_num

/-! ### Connectivity is needed -/

/-- **Connectivity is needed in the transfer-current theorem**: on two vertices without an edge,
for the empty family of pairs, the probability is `0` and the determinant is `1`. -/
theorem ust_bot_forall_mem_ne_det (e : Fin 0 → Fin 2 × Fin 2) :
    (⊥ : SimpleGraph (Fin 2)).unitNetwork.ust.real {T | ∀ i, s((e i).1, (e i).2) ∈ T} ≠
      (Matrix.of fun i j =>
        (⊥ : SimpleGraph (Fin 2)).unitNetwork.transferCurrent (e i) (e j)).det := by
  rw [ust_eq_zero_of_not_connected _ fun h => by simpa using h.preconnected 0 1]
  simp

end TauCeti.Examples.ElectricalNetworkBurtonPemantle
