/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.CoverTime
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.EffectiveResistance
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Probability.MarkovChain.SpanningTreeBound

/-!
# Mean cover times on two and three vertices

These networks compare the bounds of `TauCeti.Combinatorics.ElectricalNetwork.CoverTime` with exact
mean cover times.

* On the unit path `0 — 1 — 2` the walk from `0` has visited every vertex when it has gone from `0`
  to `1` and then to `2`, so `E_0 τ_cov ≤ E_0 τ_1 + E_1 τ_2 = 1 + 3`
  (`ProbabilityTheory.Kernel.meanCoverTime_dirac_support_le_sum_darts`). This is an equality, since
  `E_0 τ_cov ≥ E_0 τ_2 = 4`. The bound `c_G (n - 1)` is `4 · 2 = 8`.

On two vertices the walk from `0` has visited every vertex when it first hits `1`. If an edge joins
them, the walk leaves `0` at each step with probability `c(0, 1) / c(0)`, so
`E_0 τ_cov = c(0) / c(0, 1)`. Such networks show that the bound `c_G (n - 1)` needs conductances of
at least `1`, that the bound `3 n ^ 2` for regular graphs needs the absence of loops, and that both
need connectedness.

* *Conductances below `1`.* On a single edge of conductance `1 / 4` the walk crosses the edge at its
  first step, so `E_0 τ_cov = 1`, above `c_G (n - 1) = 1 / 2`.
* *Loops.* On a unit edge with a loop of conductance `12` at each end every weight is `13`, and
  `E_0 τ_cov = 13`, above `3 n ^ 2 = 12`. It is also above `2 m (n - 1) = 2`, where `m = 1` is the
  number of edges, but not above `c_G (n - 1) = 26`: the total weight `c_G` counts the loops.
* *Connectedness.* With no edge the walk never leaves `0`, so `E_0 τ_cov = ⊤`, while
  `c_G (n - 1) = 0` and `3 n ^ 2 = 12`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, §11.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples.ElectricalNetworkCoverTime

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkEffectiveResistance
  ElectricalNetworkHittingTime

/-- **The mean cover time of the unit path from an end** is `E_0 τ_cov = 4`: going from `0` to `1`
and then to `2` visits every vertex and takes `1 + 3` steps in the mean, and hitting `2` already
takes `4`. -/
theorem meanCoverTime_unitPath : unitPath.walk.meanCoverTime (Measure.dirac 0) univ = 4 := by
  refine le_antisymm ?_ (meanHittingTime_unitPath ▸ Kernel.meanHittingTime_le_meanCoverTime
    (mem_univ 2))
  let p : unitPath.graph.Walk 0 2 :=
    .cons (by simp [unitPath_cond] : unitPath.graph.Adj 0 1)
      (.cons (by simp [unitPath_cond] : unitPath.graph.Adj 1 2) .nil)
  have hp : p.support.toFinset = univ := by decide
  rw [← hp]
  refine (unitPath.walk.meanCoverTime_dirac_support_le_sum_darts p
    fun z _ => measurableSet_singleton z).trans_eq ?_
  norm_num [p, meanHittingTime_unitPath_zero_one, meanHittingTime_unitPath_one_two]

/-! ### Two vertices -/

/-- **The mean cover time on two vertices.** If an edge joins the vertices `0` and `1`, the walk
crosses it from `0` with probability `c(0, 1) / c(0)` at each step, so `E_0 τ_cov = c(0) / c(0, 1)`.
Loops are allowed. -/
theorem meanCoverTime_fin_two {N : ElectricalNetwork (Fin 2)} (h : 0 < N.cond 0 1) :
    N.walk.meanCoverTime (Measure.dirac 0) univ = ENNReal.ofReal (N.weight 0 / N.cond 0 1) := by
  have hN : N.graph.Preconnected :=
    (SimpleGraph.connected_of_exists_adj_lt 0 fun v hv => by
      obtain rfl : v = 1 := by omega
      exact ⟨0, by decide, N.graph_adj.2 ⟨by decide, h⟩⟩).preconnected
  have hfin := N.meanHittingTime_walk_ne_top hN 0 1
  -- By first-step analysis `c(0, 1) E_0 τ_1 = c(0)`.
  have h0 : N.cond 0 1 * (N.walk.meanHittingTime (Measure.dirac 0) {1}).toReal = N.weight 0 := by
    simpa [Fin.sum_univ_two] using
      N.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight (by decide) hfin
  rw [show (univ : Finset (Fin 2)) = insert 0 {1} by decide,
    Kernel.meanCoverTime_dirac_insert_self (measurableSet_singleton 0),
    Kernel.meanCoverTime_singleton, ← h0, mul_div_cancel_left₀ _ h.ne', ENNReal.ofReal_toReal hfin]

/-- On a single edge of positive conductance the walk crosses the edge at its first step, so
`E_0 τ_cov = 1`. -/
theorem meanCoverTime_singleEdge {c : ℝ≥0} (hc : c ≠ 0) :
    (singleEdge c).walk.meanCoverTime (Measure.dirac 0) univ = 1 := by
  rw [meanCoverTime_fin_two (by simpa [singleEdge_cond] using pos_iff_ne_zero.2 hc)]
  simp [weight_eq_sum, singleEdge_cond, hc]

/-- **Conductances of at least `1` are needed** in the bound `E_x τ_cov ≤ c_G (n - 1)`
(`TauCeti.ElectricalNetwork.meanCoverTime_le_totalWeight_mul`): on a single edge of conductance
`1 / 4` the right side is `1 / 2` and the mean cover time is `1`. -/
theorem totalWeight_mul_lt_meanCoverTime_singleEdge :
    ENNReal.ofReal ((singleEdge (1 / 4)).totalWeight * (Fintype.card (Fin 2) - 1)) <
      (singleEdge (1 / 4)).walk.meanCoverTime (Measure.dirac 0) univ := by
  rw [meanCoverTime_singleEdge (by norm_num), ENNReal.ofReal_lt_one]
  norm_num [totalWeight_def, weight_eq_sum, singleEdge_cond]

/-- The unit edge `0 — 1` with a loop of conductance `ℓ` at each end. -/
noncomputable def edgeWithLoops (ℓ : ℝ≥0) : ElectricalNetwork (Fin 2) where
  cond i j := if i = j then (ℓ : ℝ) else 1
  symm i j := by simp only [eq_comm]
  nonneg i j := by split_ifs <;> simp

/-- The conductances of the unit edge with a loop at each end. -/
theorem edgeWithLoops_cond (ℓ : ℝ≥0) (i j : Fin 2) :
    (edgeWithLoops ℓ).cond i j = if i = j then (ℓ : ℝ) else 1 :=
  (rfl)

/-- Both vertices of the unit edge with a loop of conductance `ℓ` at each end have weight
`1 + ℓ`. -/
theorem weight_edgeWithLoops (ℓ : ℝ≥0) (i : Fin 2) : (edgeWithLoops ℓ).weight i = 1 + ℓ := by
  fin_cases i <;> simp [weight_eq_sum, edgeWithLoops_cond, add_comm]

/-- On the unit edge with a loop of conductance `ℓ` at each end, the walk crosses the edge with
probability `1 / (1 + ℓ)` at each step, so `E_0 τ_cov = 1 + ℓ`. -/
theorem meanCoverTime_edgeWithLoops (ℓ : ℝ≥0) :
    (edgeWithLoops ℓ).walk.meanCoverTime (Measure.dirac 0) univ = 1 + ℓ := by
  rw [meanCoverTime_fin_two (by simp [edgeWithLoops_cond]), weight_edgeWithLoops]
  simp [edgeWithLoops_cond, ENNReal.ofReal_add]

/-- **Loops are excluded** from the bound `E_x τ_cov ≤ 3 n ^ 2` for regular graphs
(`TauCeti.ElectricalNetwork.meanCoverTime_le_three_mul_sq`): on the unit edge with a loop of
conductance `12` at each end every weight is `13`, and the mean cover time is `13`, above
`3 · 2 ^ 2 = 12`. -/
theorem three_mul_sq_lt_meanCoverTime_edgeWithLoops :
    3 * (Fintype.card (Fin 2) : ℝ≥0∞) ^ 2 <
      (edgeWithLoops 12).walk.meanCoverTime (Measure.dirac 0) univ := by
  rw [meanCoverTime_edgeWithLoops]
  norm_num

/-- **Connectedness is needed** in both bounds: on two vertices with no edge the walk never leaves
`0`, so the mean cover time is infinite. -/
theorem meanCoverTime_noEdge : noEdge.walk.meanCoverTime (Measure.dirac 0) univ = ⊤ :=
  top_le_iff.1 (meanHittingTime_noEdge.1 ▸ Kernel.meanHittingTime_le_meanCoverTime (mem_univ 1))

end TauCeti.Examples.ElectricalNetworkCoverTime
