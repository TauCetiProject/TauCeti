/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.SpectralGap
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.HittingTime

/-!
# The Poincaré inequality from hitting times on small networks

* On the unit edge `01` with a unit loop at `0`, `E_0 τ_1 = 2` and the potential `f = (1, 0)` has
  `∑ x, c x * f x ^ 2 = 2` and energy `1`: the bound
  `TauCeti.ElectricalNetwork.sum_weight_mul_sq_le_iSup_meanHittingTime_mul` is an equality when a
  single vertex lies outside the target.
* On the triangle with conductances `c(0, 1) = 1`, `c(0, 2) = 2` and `c(1, 2) = 3` and a unit loop
  at `2`, the mean hitting times of `2` are `E_0 τ_2 = 16 / 11` and `E_1 τ_2 = 15 / 11`, so the
  spectral gap of the walk is at least `11 / 16`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Examples.ElectricalNetworkSpectralGap

open TauCeti ElectricalNetwork
open ElectricalNetworkEscapeProbability (loopEdge loopEdge_cond)
open ElectricalNetworkCapacity (triangle triangle_cond preconnected_triangle)

/-- **Equality in the energy bound**: on the unit edge with a unit loop at `0`, the potential
`(1, 0)` satisfies `∑ x, c x * f x ^ 2 = E_0 τ_1 * D(f)`. -/
theorem sum_weight_mul_sq_loopEdge :
    ENNReal.ofReal (∑ x, loopEdge.weight x * (![1, 0] : Fin 2 → ℝ) x ^ 2) =
      loopEdge.walk.meanHittingTime (Measure.dirac 0) {1} *
        ENNReal.ofReal (loopEdge.dirichletEnergy ![1, 0]) := by
  rw [ElectricalNetworkHittingTime.meanHittingTime_loopEdge]
  simp [weight_eq_sum, loopEdge_cond, dirichletEnergy_def]
  norm_num

/-- On the triangle the mean hitting times of `2` are `16 / 11` from `0` and `15 / 11` from `1`. -/
theorem toReal_meanHittingTime_triangle :
    (fun x => (triangle.walk.meanHittingTime (Measure.dirac x) {2}).toReal) =
      ![16 / 11, 15 / 11, 0] := by
  have hw : ∀ x, 0 < triangle.weight x := by
    intro x
    fin_cases x <;> simp [weight_eq_sum, triangle_cond, Fin.sum_univ_three] <;> norm_num
  refine ((Kernel.eq_toReal_meanHittingTime_iff fun x => ?_).2 ⟨by simp, fun x hx => ?_⟩).symm
  · exact (Kernel.reaches_def x 2).1
      (triangle.reaches_walk_of_reachable (preconnected_triangle x 2))
  · simp_rw [measureReal_def, triangle.toReal_walk_apply_singleton (hw x)]
    fin_cases x
    · simp [weight_eq_sum, triangle_cond, Fin.sum_univ_three]
      norm_num
    · simp [weight_eq_sum, triangle_cond, Fin.sum_univ_three]
      norm_num
    · simp at hx

/-- **The spectral gap of the triangle** is at least `11 / 16 = 1 / max_y E_y τ_2`. -/
theorem le_spectralGap_triangle :
    11 / 16 ≤ triangle.walk.spectralGap triangle.stationaryMeasure := by
  have h := triangle.one_le_spectralGap_mul_iSup_meanHittingTime preconnected_triangle 2
  have hT : ⨆ y, triangle.walk.meanHittingTime (Measure.dirac y) {2} ≤
      ENNReal.ofReal (16 / 11) := by
    refine iSup_le fun y => ?_
    rw [← ENNReal.ofReal_toReal (triangle.meanHittingTime_walk_ne_top preconnected_triangle y 2)]
    refine ENNReal.ofReal_le_ofReal ((congrFun toReal_meanHittingTime_triangle y).trans_le ?_)
    fin_cases y <;> norm_num
  have h' := h.trans (mul_le_mul_right hT _)
  rw [← ENNReal.ofReal_mul Kernel.spectralGap_nonneg, ENNReal.one_le_ofReal] at h'
  linarith

end TauCeti.Examples.ElectricalNetworkSpectralGap
