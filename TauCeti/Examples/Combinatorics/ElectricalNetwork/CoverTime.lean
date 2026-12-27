/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.CoverTime
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.EffectiveResistance
import TauCeti.Combinatorics.ElectricalNetwork.Complete
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Examples.Combinatorics.ElectricalNetwork.EdgeResistance
import TauCeti.Probability.MarkovChain.SpanningTreeBound

/-!
# Mean cover times of small networks and complete graphs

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

Matthews' bounds through resistance bound the mean cover time above by `c_G r H_(n - 1)` when every
resistance is at most `r`, and below by `c_G R(a ↔ b) / 2` from one of `a` and `b`.

* *The unit 4-cycle.* Neighbours are at resistance `3 / 4` and opposite vertices at resistance `1`,
  and `c_G = 8`. So `E_x τ_cov ≤ 8 · (1 + 1/2 + 1/3) = 44/3` from every vertex, and the mean cover
  time from `0` or from `2` is at least `8 · 1 / 2 = 4`. The exact value from every vertex, not
  computed here, is `6`.
* *Complete graphs.* On `n` vertices with unit conductances, distinct vertices are at resistance
  `2 / n` and `c_G = n (n - 1)`. So `E_x τ_cov ≤ 2 (n - 1) H_(n - 1)`, and the mean cover time from
  one of two distinct vertices is at least `n - 1`. The exact value, not computed here, is
  `(n - 1) H_(n - 1)` by the coupon collector's argument, so here the upper bound is off by a factor
  `2`: the largest mean hitting time is `n - 1`, half the commute time.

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

/-! ### Matthews' bounds through resistance -/

/-- **All resistances of the unit 4-cycle are at most `1`.** Two neighbours are joined by a unit
edge, and two opposite vertices are at resistance `1`. -/
theorem effResistance_unitSquare_le_one (a b : Fin 4) : unitSquare.effResistance a b ≤ 1 := by
  have h13 : unitSquare.effResistance 1 3 = 1 := by
    have hW : ∀ x ∉ ({1, 3} : Set (Fin 4)), unitSquare.HarmonicAt ![1, 2, 1, 0] x := by
      intro x hx
      fin_cases x
      · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
      · simp at hx
      · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
      · simp at hx
    rw [unitSquare.effResistance_eq_div unitSquare_preconnected hW (by norm_num),
      Fin.sum_univ_four]
    norm_num [unitSquare_cond]
  have hadj {a b : Fin 4} (h : unitSquare.cond a b = 1) : unitSquare.effResistance a b ≤ 1 := by
    simpa [h] using unitSquare.cond_mul_effResistance_le_one a b
  fin_cases a <;> fin_cases b
  all_goals first
    | exact (unitSquare.effResistance_self _).trans_le zero_le_one
    | exact effResistance_unitSquare_zero_two.le
    | exact h13.le
    | exact (unitSquare.effResistance_comm _ _).trans_le effResistance_unitSquare_zero_two.le
    | exact (unitSquare.effResistance_comm _ _).trans_le h13.le
    | exact hadj (by simp [unitSquare_cond])

/-- **Matthews' upper bound on the unit 4-cycle**: every resistance is at most `1` and `c_G = 8`,
so from every vertex `E_x τ_cov ≤ 8 · (1 + 1/2 + 1/3) = 44/3`. -/
theorem meanCoverTime_unitSquare_le (x : Fin 4) :
    unitSquare.walk.meanCoverTime (Measure.dirac x) univ ≤ 44 / 3 := by
  refine (unitSquare.meanCoverTime_dirac_univ_le_totalWeight_mul_mul_harmonic
    unitSquare_preconnected effResistance_unitSquare_le_one x).trans_eq ?_
  rw [show unitSquare.totalWeight * 1 * (harmonic (Fintype.card (Fin 4) - 1) : ℝ) = 44 / 3 by
    norm_num [totalWeight_def, weight_unitSquare, harmonic_succ],
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **The lower bound through resistance on the unit 4-cycle**: the opposite vertices `0` and `2`
are at resistance `1` and `c_G = 8`, so the mean cover time from one of them is at least
`8 · 1 / 2 = 4`. -/
theorem four_le_max_meanCoverTime_unitSquare :
    4 ≤ max (unitSquare.walk.meanCoverTime (Measure.dirac 0) univ)
      (unitSquare.walk.meanCoverTime (Measure.dirac 2) univ) := by
  refine le_trans (le_of_eq ?_)
    (unitSquare.totalWeight_mul_effResistance_div_two_le_max_meanCoverTime (mem_univ 0)
      (mem_univ 2))
  norm_num [effResistance_unitSquare_zero_two, totalWeight_def, weight_unitSquare]

section Complete

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- On `n` vertices, the complete graph with unit conductances has total weight `n (n - 1)`. -/
theorem totalWeight_unitNetwork_top :
    (⊤ : SimpleGraph V).unitNetwork.totalWeight = Fintype.card V * (Fintype.card V - 1) := by
  rw [totalWeight_def,
    sum_congr rfl fun x _ => ElectricalNetworkEdgeResistance.weight_unitNetwork_top x]
  simp [mul_sub]

/-- **Matthews' upper bound on the complete graph.** On `n` vertices every resistance is at most
`2 / n` and `c_G = n (n - 1)`, so from every vertex `E_x τ_cov ≤ 2 (n - 1) H_(n - 1)`. -/
theorem meanCoverTime_unitNetwork_top_le (x : V) :
    (⊤ : SimpleGraph V).unitNetwork.walk.meanCoverTime (Measure.dirac x) univ ≤
      ENNReal.ofReal (2 * (Fintype.card V - 1) * harmonic (Fintype.card V - 1)) := by
  have : Nonempty V := ⟨x⟩
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hr (a b : V) :
      (⊤ : SimpleGraph V).unitNetwork.effResistance a b ≤ 2 / Fintype.card V := by
    rcases eq_or_ne a b with rfl | hab
    · simp only [effResistance_self]
      positivity
    · exact (SimpleGraph.effResistance_unitNetwork_top hab).le
  refine ((⊤ : SimpleGraph V).unitNetwork.meanCoverTime_dirac_univ_le_totalWeight_mul_mul_harmonic
    (by simp) hr x).trans_eq ?_
  rw [totalWeight_unitNetwork_top]
  congr 1
  field_simp

/-- **The lower bound through resistance on the complete graph.** For two distinct vertices of the
complete graph on `n` vertices, `R(x ↔ y) = 2 / n` and `c_G = n (n - 1)`, so the mean cover time
from one of them is at least `n - 1`. -/
theorem card_sub_one_le_max_meanCoverTime_unitNetwork_top {x y : V} (hxy : x ≠ y) :
    ENNReal.ofReal (Fintype.card V - 1) ≤
      max ((⊤ : SimpleGraph V).unitNetwork.walk.meanCoverTime (Measure.dirac x) univ)
        ((⊤ : SimpleGraph V).unitNetwork.walk.meanCoverTime (Measure.dirac y) univ) := by
  have : Nonempty V := ⟨x⟩
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine le_trans (le_of_eq ?_)
    ((⊤ : SimpleGraph V).unitNetwork.totalWeight_mul_effResistance_div_two_le_max_meanCoverTime
      (mem_univ x) (mem_univ y))
  rw [totalWeight_unitNetwork_top, SimpleGraph.effResistance_unitNetwork_top hxy]
  congr 1
  field_simp

end Complete

end TauCeti.Examples.ElectricalNetworkCoverTime
