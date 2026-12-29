/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.HitBefore
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.HittingTime

/-!
# Series and parallel reductions

These small networks illustrate the series and parallel laws for effective resistance,
the equality and strict cases of the triangle inequality, and the role of connectivity in
Rayleigh's monotonicity law.

* A single edge of conductance `c` has `R = 1 / c`: a resistor of resistance `1 / c`.
* Series: on the path `0 — 1 — 2` with `c(0, 1) = 1` and `c(1, 2) = 2`, `R(0 ↔ 2) = 1 + 1/2`.
* Parallel: on the unit triangle, `R(0 ↔ 2) = 2/3`, a unit resistor in parallel with two in series
  (`TauCeti.Examples.ElectricalNetworkCommuteTime.effResistance_unitTriangle`). The plausible wrong
  definition `R(a ↔ z) = 1 / c(a, z)` would give `1`.
* On the unit 4-cycle, `R = 3/4` between neighbours, a unit resistor in parallel with three in
  series, and `R = 1` between opposite vertices, two paths of two unit resistors in parallel.
  The walk between opposite vertices takes four steps on average in each direction.
* On two vertices with no edge the grounded Laplacian is the `1 × 1` zero matrix, and the
  effective resistance takes the junk value `0`. The product with the total weight vanishes
  even though both mean hitting times are infinite.
* The triangle inequality `R(x ↔ z) ≤ R(x ↔ y) + R(y ↔ z)` is an equality along the unit path
  through its middle vertex, a cut vertex, and is strict on the unit triangle, `2/3 < 4/3`.
* Rayleigh's monotonicity law: adding the unit edge `02` to the unit path, which has
  `R(0 ↔ 2) = 2`, gives the unit triangle, with `R(0 ↔ 2) = 2/3`. Its connectivity hypothesis is
  needed: raising the conductance of the missing edge between two vertices from `0` to `1` raises
  the effective resistance from the junk value `0` to `1`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §9.4 and Theorem 9.12.
* P. G. Doyle and J. L. Snell, *Random walks and electric networks*, Carus Mathematical
  Monographs 22, Mathematical Association of America, 1984, §1.3.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Examples.ElectricalNetworkEffectiveResistance

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime
open ElectricalNetworkHitBefore (pathNetwork pathNetwork_cond)
open ElectricalNetworkHittingTime (noEdge noEdge_cond)

/-! ### A single edge -/

/-- Two vertices joined by an edge of conductance `c`. -/
noncomputable def singleEdge (c : ℝ≥0) : ElectricalNetwork (Fin 2) where
  cond i j := if i = j then 0 else (c : ℝ)
  symm i j := by simp only [eq_comm]
  nonneg i j := by split_ifs <;> simp

/-- The conductances of a single edge. -/
theorem singleEdge_cond (c : ℝ≥0) (i j : Fin 2) :
    (singleEdge c).cond i j = if i = j then 0 else (c : ℝ) :=
  (rfl)

/-- **A single resistor**: an edge of conductance `c` has effective resistance `1 / c`. For
`c = 0` the network is disconnected and both sides are `0`. -/
theorem effResistance_singleEdge (c : ℝ≥0) : (singleEdge c).effResistance 0 1 = (c : ℝ)⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine ((singleEdge 0).effResistance_eq_zero_of_not_connected (fun h => ?_) 0 1).trans
      (by simp)
    simpa [weight_eq_sum, singleEdge_cond] using
      weight_pos_of_preconnected (singleEdge 0) h.preconnected 0
  have hN : (singleEdge c).graph.Preconnected := by
    have h01 : (singleEdge c).graph.Adj 0 1 :=
      (singleEdge c).graph_adj.2 ⟨by decide, by simpa [singleEdge_cond] using pos_iff_ne_zero.2 hc⟩
    intro u v
    fin_cases u <;> fin_cases v
    exacts [.refl _, h01.reachable, h01.symm.reachable, .refl _]
  have hW : ∀ x ∉ ({0, 1} : Set (Fin 2)), (singleEdge c).HarmonicAt ![1, 0] x := by
    intro x hx
    fin_cases x <;> simp at hx
  rw [(singleEdge c).effResistance_eq_div hN hW (by simp), Fin.sum_univ_two]
  simp [singleEdge_cond]

/-- A single edge of conductance `3` has effective resistance `1/3`. -/
theorem effResistance_singleEdge_three : (singleEdge 3).effResistance 0 1 = 1 / 3 := by
  simp [effResistance_singleEdge]

/-! ### Series -/

/-- The path `0 — 1 — 2` with conductances `1` and `2` is connected. -/
theorem pathNetwork_preconnected : pathNetwork.graph.Preconnected :=
  graph_preconnected_of_adj (by simp [pathNetwork_cond]) (by simp [pathNetwork_cond])

/-- **Resistors in series**: on the path `0 — 1 — 2` with conductances `1` and `2`, the
resistances `1` and `1/2` add up to `R(0 ↔ 2) = 3/2`. -/
theorem effResistance_pathNetwork : pathNetwork.effResistance 0 2 = 3 / 2 := by
  have hW : ∀ x ∉ ({0, 2} : Set (Fin 3)), pathNetwork.HarmonicAt ![3 / 2, 1 / 2, 0] x := by
    intro x hx
    fin_cases x
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_three, pathNetwork_cond]
    · simp at hx
  rw [pathNetwork.effResistance_eq_div pathNetwork_preconnected hW (by norm_num),
    Fin.sum_univ_three]
  norm_num [pathNetwork_cond]

/-! ### Parallel -/

/-- **Effective resistance is not the inverse conductance of the direct edge**: on the unit
triangle `R(0 ↔ 2) = 2/3`, while `1 / c(0, 2) = 1`. -/
theorem effResistance_unitTriangle_ne_inv_cond :
    unitTriangle.effResistance 0 2 ≠ (unitTriangle.cond 0 2)⁻¹ := by
  rw [effResistance_unitTriangle]
  norm_num [unitTriangle_cond]

/-! ### The unit 4-cycle -/

/-- The cycle `0 — 1 — 2 — 3 — 0` with unit conductances. -/
noncomputable def unitSquare : ElectricalNetwork (Fin 4) where
  cond i j := ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the unit 4-cycle. -/
theorem unitSquare_cond (i j : Fin 4) :
    unitSquare.cond i j = ![![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0]] i j :=
  (rfl)

/-- Each vertex of the unit square has weight two. -/
theorem weight_unitSquare (x : Fin 4) : unitSquare.weight x = 2 := by
  fin_cases x <;> norm_num [weight_eq_sum, Fin.sum_univ_four, unitSquare_cond]

/-- The unit 4-cycle is connected. -/
theorem unitSquare_preconnected : unitSquare.graph.Preconnected := by
  have h01 : unitSquare.graph.Adj 0 1 :=
    unitSquare.graph_adj.2 ⟨by decide, by simp [unitSquare_cond]⟩
  have h12 : unitSquare.graph.Adj 1 2 :=
    unitSquare.graph_adj.2 ⟨by decide, by simp [unitSquare_cond]⟩
  have h03 : unitSquare.graph.Adj 0 3 :=
    unitSquare.graph_adj.2 ⟨by decide, by simp [unitSquare_cond]⟩
  have h (u : Fin 4) : unitSquare.graph.Reachable 0 u := by
    fin_cases u
    exacts [.refl _, h01.reachable, h01.reachable.trans h12.reachable, h03.reachable]
  exact fun u v => (h u).symm.trans (h v)

/-- **Neighbours on the unit 4-cycle**: the unit edge `01` in parallel with the path of three
unit edges through `3` and `2` gives `R(0 ↔ 1) = 1 / (1 + 1/3) = 3/4`. -/
theorem effResistance_unitSquare_zero_one : unitSquare.effResistance 0 1 = 3 / 4 := by
  have hW : ∀ x ∉ ({0, 1} : Set (Fin 4)), unitSquare.HarmonicAt ![3, 0, 1, 2] x := by
    intro x hx
    fin_cases x
    · simp at hx
    · simp at hx
    all_goals norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
  rw [unitSquare.effResistance_eq_div unitSquare_preconnected hW (by norm_num),
    Fin.sum_univ_four]
  norm_num [unitSquare_cond]

/-- On the unit 4-cycle, the voltage of the unit current from `0` to `2` is `(1, 1/2, 0, 1/2)`. -/
theorem voltage_unitSquare_zero_two :
    unitSquare.voltage 0 2 = ![1, 1 / 2, 0, 1 / 2] := by
  refine unitSquare.voltage_eq_of_harmonicAt unitSquare_preconnected
    (fun x hx => ?_) (by simp) ?_
  · fin_cases x
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
  · norm_num [Fin.sum_univ_four, unitSquare_cond]

/-- **Opposite vertices of the unit 4-cycle**: two paths of two unit edges in parallel give
`R(0 ↔ 2) = 1 / (1/2 + 1/2) = 1`. -/
theorem effResistance_unitSquare_zero_two : unitSquare.effResistance 0 2 = 1 := by
  simp [effResistance_def, voltage_unitSquare_zero_two]

/-- **The other pair of opposite vertices of the unit 4-cycle** is also at resistance
`R(1 ↔ 3) = 1`: the potential `![1, 2, 1, 0]` is harmonic at `0` and `2` and sends the current
`1 + 1 = 2` out of `1`. -/
theorem effResistance_unitSquare_one_three : unitSquare.effResistance 1 3 = 1 := by
  have hW : ∀ x ∉ ({1, 3} : Set (Fin 4)), unitSquare.HarmonicAt ![1, 2, 1, 0] x := by
    intro x hx
    fin_cases x
    · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_four, unitSquare_cond]
    · simp at hx
  rw [unitSquare.effResistance_eq_div unitSquare_preconnected hW (by norm_num), Fin.sum_univ_four]
  norm_num [unitSquare_cond]

/-- The mean round trip between opposite vertices of the unit square takes eight steps. -/
theorem meanHittingTime_add_meanHittingTime_unitSquare :
    unitSquare.walk.meanHittingTime (Measure.dirac 0) {2} +
      unitSquare.walk.meanHittingTime (Measure.dirac 2) {0} = 8 := by
  rw [meanHittingTime_add_meanHittingTime _ unitSquare_preconnected,
    effResistance_unitSquare_zero_two]
  norm_num [totalWeight_def, weight_unitSquare]

/-- The mean time from `0` to `2` on the unit square is four steps. -/
theorem meanHittingTime_unitSquare_zero_two :
    unitSquare.walk.meanHittingTime (Measure.dirac 0) {2} = 4 := by
  -- The current out of zero determines the sum of the two intermediate voltages.
  have h := unitSquare.sum_cond_mul_voltage_sub_eq_one unitSquare_preconnected
    (a := 0) (z := 2) (by decide)
  rw [meanHittingTime_walk_eq_sum _ unitSquare_preconnected]
  suffices ∑ x, unitSquare.weight x * unitSquare.voltage 0 2 x = 4 by
    rw [this]
    norm_num
  norm_num [weight_unitSquare, Fin.sum_univ_four, unitSquare_cond, ← effResistance_def,
    effResistance_unitSquare_zero_two] at h ⊢
  linarith

/-- The mean time from `2` to `0` on the unit square is four steps. -/
theorem meanHittingTime_unitSquare_two_zero :
    unitSquare.walk.meanHittingTime (Measure.dirac 2) {0} = 4 := by
  rw [← ENNReal.add_right_inj (unitSquare.meanHittingTime_walk_ne_top unitSquare_preconnected 0 2),
    meanHittingTime_add_meanHittingTime_unitSquare, meanHittingTime_unitSquare_zero_two]
  norm_num

/-! ### Two vertices with no edge -/

/-- On two vertices with no edge, the Laplacian grounded at `1` is the `1 × 1` zero matrix. -/
theorem groundedLaplacian_noEdge : noEdge.groundedLaplacian 1 = 0 := by
  ext x y
  rw [groundedLaplacian_apply, Matrix.zero_apply]
  by_cases hxy : (x : Fin 2) = y
  · rw [← hxy, noEdge.laplacian_apply_self]
    simp [weight_eq_sum]
  · rw [noEdge.laplacian_apply_of_ne hxy]
    simp [noEdge_cond]

/-- On two vertices with no edge, the effective resistance is the junk value `0`. -/
theorem effResistance_noEdge : noEdge.effResistance 0 1 = 0 := by
  refine noEdge.effResistance_eq_zero_of_not_connected (fun h => ?_) 0 1
  simpa [weight_eq_sum] using weight_pos_of_preconnected noEdge h.preconnected 0

/-- With no edge the total weight times the effective resistance is zero. -/
theorem totalWeight_mul_effResistance_noEdge :
    noEdge.totalWeight * noEdge.effResistance 0 1 = 0 := by
  rw [effResistance_noEdge, mul_zero]

/-! ### The triangle inequality -/

/-- **Equality in the triangle inequality**: along the unit path, through the cut vertex `1`,
`R(0 ↔ 2) = 2 = R(0 ↔ 1) + R(1 ↔ 2)`. -/
theorem effResistance_unitPath_eq_add :
    unitPath.effResistance 0 2 = unitPath.effResistance 0 1 + unitPath.effResistance 1 2 := by
  rw [effResistance_unitPath, effResistance_unitPath_zero_one, effResistance_unitPath_one_two]
  norm_num

/-- On the unit triangle, `R(0 ↔ 1) = 2/3`. -/
theorem effResistance_unitTriangle_zero_one : unitTriangle.effResistance 0 1 = 2 / 3 := by
  have hW : ∀ x ∉ ({0, 1} : Set (Fin 3)), unitTriangle.HarmonicAt ![1, 0, 1 / 2] x := by
    intro x hx
    fin_cases x
    · simp at hx
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_three, unitTriangle_cond]
  rw [unitTriangle.effResistance_eq_div unitTriangle_preconnected hW (by norm_num),
    Fin.sum_univ_three]
  norm_num [unitTriangle_cond]

/-- On the unit triangle, `R(1 ↔ 2) = 2/3`. -/
theorem effResistance_unitTriangle_one_two : unitTriangle.effResistance 1 2 = 2 / 3 := by
  have hW : ∀ x ∉ ({1, 2} : Set (Fin 3)), unitTriangle.HarmonicAt ![1 / 2, 1, 0] x := by
    intro x hx
    fin_cases x
    · norm_num [harmonicAt_def, Fin.sum_univ_three, unitTriangle_cond]
    · simp at hx
    · simp at hx
  rw [unitTriangle.effResistance_eq_div unitTriangle_preconnected hW (by norm_num),
    Fin.sum_univ_three]
  norm_num [unitTriangle_cond]

/-- **A strict triangle inequality**: on the unit triangle,
`R(0 ↔ 2) = 2/3 < 4/3 = R(0 ↔ 1) + R(1 ↔ 2)`. -/
theorem effResistance_unitTriangle_lt_add :
    unitTriangle.effResistance 0 2 <
      unitTriangle.effResistance 0 1 + unitTriangle.effResistance 1 2 := by
  rw [effResistance_unitTriangle, effResistance_unitTriangle_zero_one,
    effResistance_unitTriangle_one_two]
  norm_num

/-! ### Rayleigh's monotonicity law -/

/-- Adding the unit edge `02` to the unit path gives the unit triangle. -/
theorem unitPath_cond_le_unitTriangle_cond (x y : Fin 3) :
    unitPath.cond x y ≤ unitTriangle.cond x y := by
  fin_cases x <;> fin_cases y <;> norm_num [unitPath_cond, unitTriangle_cond]

/-- **Adding an edge lowers an effective resistance**: adding the unit edge `02` to the unit path
lowers `R(0 ↔ 2)` from `2` to `2/3`, as Rayleigh's monotonicity law
`TauCeti.ElectricalNetwork.effResistance_le_of_cond_le` allows. -/
theorem effResistance_unitTriangle_lt_effResistance_unitPath :
    unitTriangle.effResistance 0 2 < unitPath.effResistance 0 2 := by
  rw [effResistance_unitTriangle, effResistance_unitPath]
  norm_num

/-- Every conductance of two vertices with no edge is at most that of a unit edge. -/
theorem noEdge_cond_le_singleEdge_one_cond (x y : Fin 2) :
    noEdge.cond x y ≤ (singleEdge 1).cond x y := by
  simp only [noEdge_cond, singleEdge_cond]
  split_ifs <;> norm_num

/-- **Rayleigh's monotonicity law needs connectivity**: raising the conductance between two
vertices from `0` to `1` raises the effective resistance from the junk value `0` to `1`. -/
theorem effResistance_noEdge_lt_effResistance_singleEdge_one :
    noEdge.effResistance 0 1 < (singleEdge 1).effResistance 0 1 := by
  rw [effResistance_noEdge, effResistance_singleEdge]
  norm_num

end TauCeti.Examples.ElectricalNetworkEffectiveResistance
