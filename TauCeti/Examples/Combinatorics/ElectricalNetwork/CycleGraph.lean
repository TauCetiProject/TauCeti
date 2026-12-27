/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.ElectricalNetwork.AldousBroder
public import TauCeti.Combinatorics.ElectricalNetwork.BurtonPemantle
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Transfer currents and first-entrance trees on a cycle

Let `N` be a network whose graph is the cycle `0, 1, …, n - 1, 0` with `n ≥ 3`, and let
`r i = (c(i, i + 1))⁻¹` be the resistance of its edge `(i, i + 1)`. The conductances of the edges
are arbitrary positive numbers, and loops are allowed. With `R = ∑ k, r k`:

* the transfer currents are `Y((i, i + 1), (j, j + 1)) = [i = j] - r i / R`: when a unit current
  enters at `i` and leaves at `i + 1`, the part `r i / R` of it goes the long way around the cycle;
* by the transfer-current theorem, the weighted uniform spanning tree contains the edges
  `(i, i + 1)`, `i ∈ S`, with probability `1 - (∑ i ∈ S, r i) / R`;
* by the Aldous–Broder theorem, the first-entrance tree of the random walk, from any initial law, is
  the cycle without the edge `(i, i + 1)` with probability `r i / R`.

For unit conductances, the first-entrance tree of the simple random walk misses each edge of the
cycle with probability `1 / n`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §§4.2 and 4.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.ElectricalNetworkCycleGraph

open TauCeti ElectricalNetwork

variable {n : ℕ} [NeZero n]

/-! ### Transfer currents and the uniform spanning tree -/

variable {N : ElectricalNetwork (Fin n)}

private theorem cond_pos (hn : 3 ≤ n) (hN : N.graph = cycleGraph n) (i : Fin n) :
    0 < N.cond i (i + 1) :=
  N.cond_pos_of_adj (hN ▸ cycleGraph_adj_add_one (by omega) i)

private theorem sum_inv_cond_pos (hn : 3 ≤ n) (hN : N.graph = cycleGraph n) :
    0 < ∑ k, (N.cond k (k + 1))⁻¹ :=
  sum_pos (fun k _ => inv_pos.2 (cond_pos hn hN k)) ⟨0, mem_univ _⟩

private theorem connected_graph (hN : N.graph = cycleGraph n) : N.graph.Connected :=
  hN ▸ connected_cycleGraph

/-- The divergence of a unit flow on a cycle at `x` only sees the two edges at `x`. -/
private theorem sum_eq_sub_of_isUnitFlow (hn : 3 ≤ n) (hN : N.graph = cycleGraph n) {a z : Fin n}
    {θ : Fin n → Fin n → ℝ} (hθ : N.IsUnitFlow a z θ) (x : Fin n) :
    ∑ y, θ x y = θ x (x + 1) - θ (x - 1) x := by
  have hsub : ∑ y ∈ {x + 1, x - 1}, θ x y = ∑ y, θ x y := by
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    simp only [mem_insert, mem_singleton, not_or] at hy
    rcases eq_or_ne x y with rfl | hxy
    · linarith [hθ.antisymm x x]
    refine hθ.support x y (N.cond_eq_zero_of_not_adj hxy fun h => ?_)
    rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj (hN ▸ h) with h | h
    · exact hy.1 h
    · exact hy.2 (eq_sub_of_add_eq h.symm)
  rw [← hsub, sum_pair (add_one_ne_sub_one hn x), hθ.antisymm x (x - 1), ← sub_eq_add_neg]

/-- **Transfer currents of a cycle.** A unit current from `i` to `i + 1` in a network on a cycle
sends the part `r i / ∑ k, r k` the long way around, where `r k` is the resistance of the edge
`(k, k + 1)`, and the rest across the edge `(i, i + 1)`. -/
theorem transferCurrent_cycleGraph (hn : 3 ≤ n) (hN : N.graph = cycleGraph n) (i j : Fin n) :
    N.transferCurrent (i, i + 1) (j, j + 1) =
      (if i = j then 1 else 0) - (N.cond i (i + 1))⁻¹ / ∑ k, (N.cond k (k + 1))⁻¹ := by
  have hne (x : Fin n) : x + 1 ≠ x := (cycleGraph_adj_add_one (by omega) x).ne'
  have hflow := N.isUnitFlow_current (connected_graph hN).preconnected (hne i).symm
  let g (x : Fin n) : ℝ := N.current i (i + 1) x (x + 1)
  have hdiv (x : Fin n) : ∑ y, N.current i (i + 1) x y = g x - g (x - 1) := by
    simpa only [g, sub_add_cancel] using sum_eq_sub_of_isUnitFlow hn hN hflow x
  -- So the current minus the direct unit is the same across every edge.
  have hstep (x : Fin n) :
      g (x + 1) - (if i = x + 1 then 1 else 0) = g x - (if i = x then 1 else 0) := by
    have h := hdiv (x + 1)
    rw [add_sub_cancel_right] at h
    rcases eq_or_ne i (x + 1) with rfl | h₁
    · rw [hflow.strength] at h
      rw [ite_eq_left rfl, ite_eq_right (hne x)]
      linarith
    rcases eq_or_ne i x with rfl | h₂
    · rw [hflow.sum_eq_neg_one] at h
      rw [ite_eq_right h₁, ite_eq_left rfl]
      linarith
    · rw [hflow.node _ (by simpa using ⟨h₁.symm, fun h => h₂ h.symm⟩)] at h
      rw [ite_eq_right h₁, ite_eq_right h₂]
      linarith
  obtain ⟨C, hconst⟩ : ∃ C, ∀ x, g x = (if i = x then 1 else 0) + C := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    refine ⟨g 0 - if i = 0 then 1 else 0, fun x => ?_⟩
    have h := apply_eq_apply_zero_of_add_one (f := fun x => g x - if i = x then 1 else 0) hstep x
    exact sub_eq_iff_eq_add'.1 h
  -- By Ohm's law the voltage drops `r x * g x` add up to `0` around the cycle.
  have hloop : ∑ x, (N.cond x (x + 1))⁻¹ * g x = 0 := by
    have h (x : Fin n) : (N.cond x (x + 1))⁻¹ * g x =
        N.voltage i (i + 1) x - N.voltage i (i + 1) (x + 1) := by
      rw [show g x = _ from N.current_apply .., inv_mul_cancel_left₀ (cond_pos hn hN x).ne']
    simp only [h, sum_sub_distrib]
    exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight 1) _).symm
  simp only [hconst, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ,
    ite_true, ← sum_mul] at hloop
  have hR := (sum_inv_cond_pos hn hN).ne'
  rw [transferCurrent_def]
  refine (hconst j).trans ?_
  rw [sub_eq_add_neg _ (_ / _), add_right_inj, ← neg_div, eq_div_iff hR]
  linarith

/-- **The uniform spanning tree of a weighted cycle.** The weighted uniform spanning tree of a
network on a cycle contains the edges `(i, i + 1)` for all `i ∈ S` with probability one minus the
share of these edges in the resistance of the cycle. For `S = univ` this is `0`. -/
theorem ust_real_forall_mem_cycleGraph (hn : 3 ≤ n) (hN : N.graph = cycleGraph n)
    (S : Finset (Fin n)) :
    N.ust.real {T | ∀ i ∈ S, s(i, i + 1) ∈ T} =
      1 - (∑ i ∈ S, (N.cond i (i + 1))⁻¹) / ∑ k, (N.cond k (k + 1))⁻¹ := by
  have h := N.ust_real_forall_mem_eq_det (connected_graph hN) (e := fun i : S => (i.val, i.val + 1))
    ((injective_mk_add_one (by omega)).comp Subtype.val_injective)
  simp only [Subtype.forall] at h
  have hmat : (Matrix.of fun i j : S => N.transferCurrent (i.val, i.val + 1) (j.val, j.val + 1)) =
      1 - Matrix.vecMulVec (fun i : S => (N.cond i (i + 1))⁻¹ / ∑ k, (N.cond k (k + 1))⁻¹) 1 := by
    ext i j
    rw [Matrix.of_apply, transferCurrent_cycleGraph hn hN, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
    simp only [Subtype.ext_iff]
  rw [h, hmat, det_one_sub_vecMulVec, sum_div, ← sum_coe_sort S]
  simp [dotProduct]

/-- For unit conductances, the uniform spanning tree of the cycle on `n` vertices contains `#S`
given edges with probability `1 - #S / n`. -/
theorem ust_real_forall_mem_unitNetwork_cycleGraph (hn : 3 ≤ n) (S : Finset (Fin n)) :
    (cycleGraph n).unitNetwork.ust.real {T | ∀ i ∈ S, s(i, i + 1) ∈ T} = 1 - #S / n := by
  rw [ust_real_forall_mem_cycleGraph hn (graph_unitNetwork _)]
  simp [cycleGraph_adj_add_one (by omega : n ≠ 1)]

/-! ### First-entrance trees -/

/-- **The first-entrance tree of a random walk on a weighted cycle** is the cycle without the edge
`(i, i + 1)` with probability `r i / ∑ k, r k`, where `r k` is the resistance of `(k, k + 1)`. The
walk may start from any initial law. -/
theorem markovChainLaw_firstEntranceTree_cycleGraph (hn : 3 ≤ n) (hN : N.graph = cycleGraph n)
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] (i : Fin n) :
    (markovChainLaw ν N.walk).real
        {ω | firstEntranceTree ω = (cycleGraph n).edgeFinset.erase s(i, i + 1)} =
      (N.cond i (i + 1))⁻¹ / ∑ k, (N.cond k (k + 1))⁻¹ := by
  classical
  have hinj := injective_mk_add_one (n := n) (by omega)
  have hE : (cycleGraph n).edgeFinset.erase s(i, i + 1) =
      (univ.erase i).image fun j => s(j, j + 1) := by
    rw [edgeFinset_cycleGraph (by omega), image_erase hinj]
  -- A spanning tree has `n - 1` edges, so it is this set as soon as it contains it.
  have hae : ({(cycleGraph n).edgeFinset.erase s(i, i + 1)} : Set (Finset (Sym2 (Fin n)))) =ᵐ[N.ust]
      {T | ∀ j ∈ univ.erase i, s(j, j + 1) ∈ T} := by
    refine Filter.eventuallyEqSet_iff.2 (N.ae_ust_mem_spanningTrees.mono fun T hT => ?_)
    have hcard := card_add_one_of_mem_spanningTrees hT
    rw [Set.mem_singleton_iff, hE, Set.mem_ofPred_eq, ← image_subset_iff]
    refine ⟨fun h => h.ge, fun h => (eq_of_subset_of_card_le h ?_).symm⟩
    rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ i), card_univ]
    omega
  have hsum := sum_erase_add univ (fun k => (N.cond k (k + 1))⁻¹) (mem_univ i)
  rw [measureReal_def, N.markovChainLaw_firstEntranceTree_eq (connected_graph hN).preconnected,
    ← measureReal_def, measureReal_congr hae, ust_real_forall_mem_cycleGraph hn hN,
    one_sub_div (sum_inv_cond_pos hn hN).ne', ← hsum, add_sub_cancel_left]

/-- **The first-entrance tree of the simple random walk on a cycle** of length `n` is the cycle
without a given edge with probability `1 / n`. The walk may start from any initial law. -/
theorem markovChainLaw_firstEntranceTree_unitNetwork_cycleGraph (hn : 3 ≤ n)
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] {e : Sym2 (Fin n)}
    (he : e ∈ (cycleGraph n).edgeSet) :
    (markovChainLaw ν (cycleGraph n).unitNetwork.walk).real
      {ω | firstEntranceTree ω = (cycleGraph n).edgeFinset.erase e} = (n : ℝ)⁻¹ := by
  rw [← mem_edgeFinset, edgeFinset_cycleGraph (by omega)] at he
  obtain ⟨i, -, rfl⟩ := mem_image.1 he
  rw [markovChainLaw_firstEntranceTree_cycleGraph hn (graph_unitNetwork _)]
  simp [cycleGraph_adj_add_one (by omega : n ≠ 1)]

end TauCeti.Examples.ElectricalNetworkCycleGraph
