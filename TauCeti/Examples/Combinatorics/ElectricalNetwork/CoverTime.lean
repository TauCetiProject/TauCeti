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
import TauCeti.Probability.MarkovChain.MatthewsBound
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
  one of two distinct vertices is at least `n - 1`.

On the complete graph every mean hitting time between distinct vertices is the same, so Matthews'
bounds through mean hitting times, `t_min H_(n - 1) ≤ E_x τ_cov ≤ t_hit H_(n - 1)`, coincide
(`ProbabilityTheory.Kernel.meanCoverTime_dirac_univ_eq_mul_harmonic`).

* *Complete graphs, exactly.* With unit conductances `E_a τ_b = n - 1`, half the commute time, so
  `E_x τ_cov = (n - 1) H_(n - 1)` from every vertex; for `n = 4` it is `11/2`. The upper bound
  through resistance is off by a factor `2`.
* *Complete graphs with loops.* With a loop of conductance `ℓ` at every vertex,
  `E_a τ_b = n - 1 + ℓ` and `E_x τ_cov = (n - 1 + ℓ) H_(n - 1)`. For `ℓ = 1` the walk moves to a
  uniformly random vertex at each step, and `E_x τ_cov = n H_(n - 1)` is the coupon collector's
  mean time; for `n = 4` it is `22/3`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Example 11.3 and §11.4.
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

/-! ### Complete graphs with loops -/

section CompleteWithLoops

variable {V : Type*} [DecidableEq V]

/-- The complete graph on `V` with unit conductances and a loop of conductance `ℓ` at every
vertex. For `ℓ = 0` it is the unit network of the complete graph (`completeWithLoops_zero`); for
`ℓ = 1` its walk moves to a uniformly random vertex at each step. -/
noncomputable def completeWithLoops (ℓ : ℝ≥0) : ElectricalNetwork V where
  cond x y := if x = y then (ℓ : ℝ) else 1
  symm x y := by simp only [eq_comm]
  nonneg x y := by split_ifs <;> simp

/-- The conductances of the complete graph with a loop of conductance `ℓ` at every vertex. -/
theorem completeWithLoops_cond (ℓ : ℝ≥0) (x y : V) :
    (completeWithLoops ℓ).cond x y = if x = y then (ℓ : ℝ) else 1 :=
  (rfl)

/-- Without loops, `completeWithLoops` is the unit network of the complete graph. -/
theorem completeWithLoops_zero : completeWithLoops 0 = (⊤ : SimpleGraph V).unitNetwork := by
  ext x y
  by_cases hxy : x = y <;> simp [completeWithLoops_cond, hxy]

/-- The graph of the complete graph with loops is the complete graph: loops are not edges. -/
@[simp]
theorem graph_completeWithLoops (ℓ : ℝ≥0) : (completeWithLoops (V := V) ℓ).graph = ⊤ := by
  ext x y
  simp +contextual [completeWithLoops_cond]

/-- On `n` vertices, every vertex of the complete graph with a loop of conductance `ℓ` at every
vertex has weight `n - 1 + ℓ`. -/
theorem weight_completeWithLoops [Fintype V] (ℓ : ℝ≥0) (x : V) :
    (completeWithLoops ℓ).weight x = Fintype.card V - 1 + ℓ := by
  have h1 (y : V) (hy : y ∈ univ.erase x) : (completeWithLoops ℓ).cond x y = 1 := by
    simp [completeWithLoops_cond, (ne_of_mem_erase hy).symm]
  rw [weight_eq_sum, ← add_sum_erase _ _ (mem_univ x), sum_congr rfl h1, sum_const,
    card_erase_of_mem (mem_univ x), card_univ, nsmul_one,
    Nat.cast_pred (Fintype.card_pos_iff.2 ⟨x⟩)]
  simp only [completeWithLoops_cond, ↓reduceIte]
  ring

end CompleteWithLoops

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

/-- **Loops are excluded** from the bound `E_x τ_cov ≤ 3 n ^ 2` for regular graphs
(`TauCeti.ElectricalNetwork.meanCoverTime_le_three_mul_sq`): on the unit edge with a loop of
conductance `12` at each end every weight is `13`, and the walk crosses the edge with probability
`1 / 13` at each step, so the mean cover time is `13`, above `3 · 2 ^ 2 = 12`. -/
theorem three_mul_sq_lt_meanCoverTime_completeWithLoops :
    3 * (Fintype.card (Fin 2) : ℝ≥0∞) ^ 2 <
      (completeWithLoops (V := Fin 2) 12).walk.meanCoverTime (Measure.dirac 0) univ := by
  rw [meanCoverTime_fin_two (by simp [completeWithLoops_cond]), weight_completeWithLoops]
  norm_num [completeWithLoops_cond]

/-- **Connectedness is needed** in both bounds: on two vertices with no edge the walk never leaves
`0`, so the mean cover time is infinite. -/
theorem meanCoverTime_noEdge : noEdge.walk.meanCoverTime (Measure.dirac 0) univ = ⊤ :=
  top_le_iff.1 (meanHittingTime_noEdge.1 ▸ Kernel.meanHittingTime_le_meanCoverTime (mem_univ 1))

/-! ### Matthews' bounds through resistance -/

/-- **All resistances of the unit 4-cycle are at most `1`.** Two neighbours are joined by a unit
edge, and two opposite vertices are at resistance `1`. -/
theorem effResistance_unitSquare_le_one (a b : Fin 4) : unitSquare.effResistance a b ≤ 1 := by
  have hadj {a b : Fin 4} (h : unitSquare.cond a b = 1) : unitSquare.effResistance a b ≤ 1 := by
    simpa [h] using unitSquare.cond_mul_effResistance_le_one a b
  fin_cases a <;> fin_cases b
  all_goals first
    | exact (unitSquare.effResistance_self _).trans_le zero_le_one
    | exact effResistance_unitSquare_zero_two.le
    | exact effResistance_unitSquare_one_three.le
    | exact (unitSquare.effResistance_comm _ _).trans_le effResistance_unitSquare_zero_two.le
    | exact (unitSquare.effResistance_comm _ _).trans_le effResistance_unitSquare_one_three.le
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

/-! ### Complete graphs -/

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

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
  rw [SimpleGraph.totalWeight_unitNetwork_top]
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
  rw [SimpleGraph.totalWeight_unitNetwork_top, SimpleGraph.effResistance_unitNetwork_top hxy]
  congr 1
  field_simp

/-- **Mean hitting times on the complete graph with loops, in `ℝ`.** On `n` vertices with a loop of
conductance `ℓ` at every vertex, `E_a τ_b = n - 1 + ℓ` for distinct vertices `a` and `b`: each step
moves to `b` with probability `1 / (n - 1 + ℓ)`. -/
theorem toReal_meanHittingTime_completeWithLoops (ℓ : ℝ≥0) {a b : V} (hab : a ≠ b) :
    ((completeWithLoops ℓ).walk.meanHittingTime (Measure.dirac a) {b}).toReal =
      Fintype.card V - 1 + ℓ := by
  set N := completeWithLoops (V := V) ℓ
  set n : ℝ := (Fintype.card V : ℝ)
  set m : V → ℝ := fun x => (N.walk.meanHittingTime (Measure.dirac x) {b}).toReal
  have hN : N.graph.Preconnected := by simp [N]
  have hmb : m b = 0 := by
    simp [m, Kernel.meanHittingTime_dirac_of_mem (measurableSet_singleton b) rfl]
  -- First-step analysis off `b`: `n * m x - ∑ y, m y = n - 1 + ℓ`.
  have key (x : V) (hx : x ≠ b) : n * m x - ∑ y, m y = n - 1 + ℓ := by
    have h := N.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight
      (Set.mem_singleton_iff.not.2 hx) (N.meanHittingTime_walk_ne_top hN x b)
    have hc (y : V) : N.cond x y * (m x - m y) = m x - m y := by
      by_cases hxy : x = y <;> simp [N, completeWithLoops_cond, hxy]
    rw [weight_completeWithLoops] at h
    rw [← h]
    simp only [m] at hc ⊢
    simp_rw [hc, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, n]
  -- Summing over the vertices other than `b` gives `∑ y, m y = (n - 1) * (n - 1 + ℓ)`.
  have hs : ∑ y, m y = (n - 1) * (n - 1 + ℓ) := by
    have h : ∑ x ∈ univ.erase b, (n * m x - ∑ y, m y) = ∑ _x ∈ univ.erase b, (n - 1 + ℓ) :=
      sum_congr rfl fun x hx => key x (ne_of_mem_erase hx)
    rw [sum_sub_distrib, ← mul_sum, sum_erase _ hmb, sum_const, sum_const,
      card_erase_of_mem (mem_univ b), card_univ, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_pred (Fintype.card_pos_iff.2 ⟨b⟩)] at h
    linear_combination h
  have : Nonempty V := ⟨a⟩
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ha := key a hab
  rw [hs] at ha
  exact mul_left_cancel₀ hn (by linear_combination ha)

/-- **Mean hitting times on the complete graph with loops.** On `n` vertices with a loop of
conductance `ℓ` at every vertex, `E_a τ_b = n - 1 + ℓ` for distinct vertices `a` and `b`. -/
theorem meanHittingTime_completeWithLoops (ℓ : ℝ≥0) {a b : V} (hab : a ≠ b) :
    (completeWithLoops ℓ).walk.meanHittingTime (Measure.dirac a) {b} =
      ENNReal.ofReal (Fintype.card V - 1 + ℓ) := by
  rw [← toReal_meanHittingTime_completeWithLoops ℓ hab,
    ENNReal.ofReal_toReal ((completeWithLoops ℓ).meanHittingTime_walk_ne_top (by simp) a b)]

/-- **The mean cover time of the complete graph with loops.** On `n` vertices with a loop of
conductance `ℓ` at every vertex, from every vertex `E_x τ_cov = (n - 1 + ℓ) H_(n - 1)`. Every mean
hitting time between distinct vertices is `n - 1 + ℓ`, so Matthews' upper and lower bounds
coincide. For `ℓ = 1` this is the coupon collector's mean time `n H_(n - 1)` to see all `n` coupons
when the first one is already seen. -/
theorem meanCoverTime_completeWithLoops (ℓ : ℝ≥0) (x : V) :
    (completeWithLoops ℓ).walk.meanCoverTime (Measure.dirac x) univ =
      ENNReal.ofReal ((Fintype.card V - 1 + ℓ) * harmonic (Fintype.card V - 1)) := by
  have hn : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  rw [Kernel.meanCoverTime_dirac_univ_eq_mul_harmonic _
    (fun a b hab => meanHittingTime_completeWithLoops ℓ hab),
    ENNReal.ofReal_mul (add_nonneg (sub_nonneg.2 hn) ℓ.coe_nonneg)]

/-- **Mean hitting times on the complete graph.** On `n` vertices, the walk on the complete graph
takes mean time `E_a τ_b = n - 1` to go from a vertex `a` to a distinct vertex `b`: half the commute
time `c_G R(a ↔ b) = n (n - 1) · 2 / n`. -/
theorem meanHittingTime_unitNetwork_top {a b : V} (hab : a ≠ b) :
    (⊤ : SimpleGraph V).unitNetwork.walk.meanHittingTime (Measure.dirac a) {b} =
      ENNReal.ofReal (Fintype.card V - 1) := by
  simpa [completeWithLoops_zero] using meanHittingTime_completeWithLoops (V := V) 0 hab

/-- **The mean cover time of the complete graph.** On `n` vertices, the walk on the complete graph
covers every vertex in mean time `E_x τ_cov = (n - 1) H_(n - 1)` from every vertex `x`. Matthews'
upper bound `t_hit H_(n - 1)` is attained, while the bound `2 (n - 1) H_(n - 1)` through resistance
(`meanCoverTime_unitNetwork_top_le`) is off by a factor `2`. -/
theorem meanCoverTime_unitNetwork_top (x : V) :
    (⊤ : SimpleGraph V).unitNetwork.walk.meanCoverTime (Measure.dirac x) univ =
      ENNReal.ofReal ((Fintype.card V - 1) * harmonic (Fintype.card V - 1)) := by
  simpa [completeWithLoops_zero] using meanCoverTime_completeWithLoops (V := V) 0 x

-- The walk on the complete graph on `4` vertices covers it in mean time `3 · (1 + 1/2 + 1/3)`.
example : (⊤ : SimpleGraph (Fin 4)).unitNetwork.walk.meanCoverTime (Measure.dirac 0) univ =
    11 / 2 := by
  rw [meanCoverTime_unitNetwork_top, show ((Fintype.card (Fin 4) : ℝ) - 1) *
      (harmonic (Fintype.card (Fin 4) - 1) : ℝ) = 11 / 2 by norm_num [harmonic_succ],
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

-- With a unit loop at every vertex, the walk on `4` vertices moves to a uniformly random vertex at
-- each step, and covers them in mean time `4 · (1 + 1/2 + 1/3)`.
example : (completeWithLoops (V := Fin 4) 1).walk.meanCoverTime (Measure.dirac 0) univ =
    22 / 3 := by
  rw [meanCoverTime_completeWithLoops, show ((Fintype.card (Fin 4) : ℝ) - 1 + (1 : ℝ≥0)) *
      (harmonic (Fintype.card (Fin 4) - 1) : ℝ) = 22 / 3 by norm_num [harmonic_succ],
    ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end Complete

end TauCeti.Examples.ElectricalNetworkCoverTime
